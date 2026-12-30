module

public import Bikeshed2Lean.Identity
public meta import Bikeshed2Lean.Identity
public import Bikeshed2Lean.Loop
public import Bikeshed2Lean.SeqLike
public import Bikeshed2Lean.Text
public meta import Lean

/-!
# Automated Proof-Discharge Tactics (`Bikeshed2Lean.Tactics`)

Provides scoped simp sets (`b2l_refine`, `b2l_pred`, `b2l_inv`) and fast-path-first
tactics (`b2l_assert`, `b2l_impossible`, `b2l_refine`, `b2l_decreases`, `b2l_bound`,
`b2l_preserves`, `b2l_sm_init`) used by compiled specification modules.
Contains zero specification-specific names or definitions.
For proof engineers only (compile-time tactics); spec editors can safely skip this file.
-/

public meta section

register_simp_attr b2l_refine
register_simp_attr b2l_pred
register_simp_attr b2l_inv

section B2LTactics

open Lean Meta Elab Tactic

/-- Collect subexpressions of `e` (excluding expressions under binders with loose bvars). -/
private def collectSubexprs : Expr → Array Expr → Array Expr
  | e@(.app f a), acc => collectSubexprs a (collectSubexprs f (acc.push e))
  | e@(.proj _ _ s), acc => collectSubexprs s (acc.push e)
  | e@(.mdata _ s), acc => collectSubexprs s (acc.push e)
  | e@(.fvar _), acc => acc.push e
  | _, acc => acc

/-- Collect all free variable IDs occurring in `e`. -/
private def collectFVarIds : Expr → FVarIdSet → FVarIdSet
  | .app f a, acc => collectFVarIds a (collectFVarIds f acc)
  | .proj _ _ s, acc => collectFVarIds s acc
  | .mdata _ s, acc => collectFVarIds s acc
  | .lam _ d b _, acc => collectFVarIds b (collectFVarIds d acc)
  | .forallE _ d b _, acc => collectFVarIds b (collectFVarIds d acc)
  | .letE _ t v b _, acc => collectFVarIds b (collectFVarIds v (collectFVarIds t acc))
  | .fvar fid, acc => acc.insert fid
  | _, acc => acc

/-- Collect all non-`let` `Option`-typed `fvar`s used as the scrutinee of `Option.elim` or `Option.getD` in `e`. -/
private def collectOptionElimFVars (lctx : LocalContext) : Expr → Array FVarId → Array FVarId
  | e@(.app f a), acc =>
    let pushIfValid (fid : FVarId) (arr : Array FVarId) : Array FVarId :=
      match lctx.find? fid with
      | some ldecl => if !ldecl.isLet && !arr.contains fid then arr.push fid else arr
      | none => arr
    let acc :=
      if e.isAppOf ``Option.elim then
        match (e.getAppArgs[2]? : Option Expr) with
        | some (.fvar fid) => pushIfValid fid acc
        | _ => acc
      else if e.isAppOf ``Option.getD then
        match (e.getAppArgs[1]? : Option Expr) with
        | some (.fvar fid) => pushIfValid fid acc
        | _ => acc
      else
        acc
    collectOptionElimFVars lctx a (collectOptionElimFVars lctx f acc)
  | .proj _ _ s, acc => collectOptionElimFVars lctx s acc
  | .mdata _ s, acc => collectOptionElimFVars lctx s acc
  | .lam _ _ b _, acc => collectOptionElimFVars lctx b acc
  | .forallE _ d b _, acc => collectOptionElimFVars lctx b (collectOptionElimFVars lctx d acc)
  | .letE _ _ v b _, acc => collectOptionElimFVars lctx b (collectOptionElimFVars lctx v acc)
  | _, acc => acc

/-- Return `true` if `ty` is a non-`Bool` finite enumeration inductive (≥ 2 nullary constructors). -/
private def isNullaryEnumType (ty : Expr) : MetaM Bool := do
  let ty ← withReducible (whnf ty)
  let some indName := ty.getAppFn.constName? | return false
  if indName == ``Bool then return false
  let env ← getEnv
  let some (.inductInfo info) := env.find? indName | return false
  if info.numParams > 0 || info.numIndices > 0 || info.ctors.length < 2 then
    return false
  for ctor in info.ctors do
    let some (.ctorInfo cinfo) := env.find? ctor | return false
    if cinfo.numFields > 0 then return false
  return true

/-- If `ty` is a non-`Bool`, non-recursive small inductive with 0 params/indices (2..32 ctors), return its constructor count. -/
private def smallInductiveCtorCount? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← withReducible (whnf ty)
  let some indName := ty.getAppFn.constName? | return none
  if indName == ``Bool then return none
  let env ← getEnv
  let some (.inductInfo info) := env.find? indName | return none
  -- Cap at 32 constructors to bound case-split fanout on large enumerations (e.g., 30+ error tags).
  if !info.isRec && info.numParams == 0 && info.numIndices == 0 && info.ctors.length ≥ 2 && info.ctors.length ≤ 32 then
    return some info.ctors.length
  return none

/-- Collect `@[b2l_*]` constants transitively reachable from `seedExprs` (following only `let` bindings actually referenced by `seedExprs`). -/
private def collectB2lDefsFrom (seedExprs : Array Expr) (usePred useRefine useInv : Bool) (maxDepth : Nat := 6) : TacticM (Array Name) :=
  withMainContext do
    let predThms ←
      if let some ext ← getSimpExtension? `b2l_pred then ext.getTheorems else pure {}
    let refThms ←
      if let some ext ← getSimpExtension? `b2l_refine then ext.getTheorems else pure {}
    let invThms ←
      if let some ext ← getSimpExtension? `b2l_inv then ext.getTheorems else pure {}
    let isAnyB2lAttr (c : Name) : Bool :=
      predThms.isDeclToUnfold c || refThms.isDeclToUnfold c || invThms.isDeclToUnfold c
    let isTargetAttr (c : Name) : Bool :=
      (usePred && predThms.isDeclToUnfold c) ||
      (useRefine && refThms.isDeclToUnfold c) ||
      (useInv && invThms.isDeclToUnfold c)
    let env ← getEnv
    let lctx ← getLCtx
    let mut visited : NameSet := {}
    let mut queue : Array (Name × Nat) := #[]
    let mut found : Array Name := #[]
    let mut visitedFVars : FVarIdSet := {}
    let mut fvarQueue : Array FVarId := #[]
    let pushConst (c : Name) (d : Nat) (vis : NameSet) (q : Array (Name × Nat)) : NameSet × Array (Name × Nat) :=
      if vis.contains c then (vis, q) else (vis.insert c, q.push (c, d))
    let seedExpr (e : Expr) (vis : NameSet) (q : Array (Name × Nat)) (visF : FVarIdSet) (fq : Array FVarId) :=
      Id.run do
        let mut vis := vis
        let mut q := q
        let mut visF := visF
        let mut fq := fq
        for c in e.getUsedConstants do
          (vis, q) := pushConst c 0 vis q
        for fid in collectFVarIds e {} do
          if !visF.contains fid then
            visF := visF.insert fid
            fq := fq.push fid
        return (vis, q, visF, fq)
    for e in seedExprs do
      (visited, queue, visitedFVars, fvarQueue) := seedExpr e visited queue visitedFVars fvarQueue
    -- Expand `let` values transitively only when their fvars are reachable from `seedExprs`.
    let mut fHead : Nat := 0
    while fHead < fvarQueue.size do
      let fid := fvarQueue[fHead]!
      fHead := fHead + 1
      if let some ldecl := lctx.find? fid then
        if ldecl.isLet then
          (visited, queue, visitedFVars, fvarQueue) := seedExpr ldecl.type visited queue visitedFVars fvarQueue
          if let some val := ldecl.value? then
            (visited, queue, visitedFVars, fvarQueue) := seedExpr val visited queue visitedFVars fvarQueue
    let mut head : Nat := 0
    while head < queue.size do
      let (c, depth) := queue[head]!
      head := head + 1
      if !isAnyB2lAttr c then continue
      if isTargetAttr c then
        found := found.push c
      if depth < maxDepth then
        if let some cinfo := env.find? c then
          if let some val := cinfo.value? then
            for dep in val.getUsedConstants do
              (visited, queue) := pushConst dep (depth + 1) visited queue
    return found

/-- Collect `@[b2l_*]` constants transitively reachable from the goal target and local `Prop` hypotheses. -/
private def collectScopedB2lDefs (usePred useRefine useInv : Bool) (maxDepth : Nat := 6) : TacticM (Array Name) :=
  withMainContext do
    let mut seeds : Array Expr := #[← getMainTarget]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
      if ← isProp ldecl.type then
        seeds := seeds.push ldecl.type
    collectB2lDefsFrom seeds usePred useRefine useInv maxDepth

/-- Collect `@[b2l_*]` constants transitively reachable from the goal target and local `Prop` hypotheses sharing any free variable with the target. -/
private def collectGoalAndLinkedPropB2lDefs (usePred useRefine useInv : Bool) (maxDepth : Nat := 12) : TacticM (Array Name) :=
  withMainContext do
    let tgt ← getMainTarget
    let tgtFVars := collectFVarIds tgt {}
    let mut seeds : Array Expr := #[tgt]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
      if ← isProp ldecl.type then
        let hypFVars := collectFVarIds ldecl.type {}
        if hypFVars.any (tgtFVars.contains ·) then
          seeds := seeds.push ldecl.type
    collectB2lDefsFrom seeds usePred useRefine useInv maxDepth

private def mkSimpIdents (names : Array Name) : MetaM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  names.mapM fun c => do
    let id := mkCIdent c
    `(Lean.Parser.Tactic.simpLemma| $id:ident)

/-- Duplicate every `Prop` hypothesis in the local context as a fresh non-dependent hypothesis,
    allowing `simp` / `simp_all` to simplify hypotheses that later `let`s or proofs depend on. -/
elab "b2l_dup_prop_hyps" : tactic => do
  let hyps ← withMainContext do
    let mut arr : Array (Name × Expr × Expr) := #[]
    let mut idx : Nat := 0
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
      if ldecl.userName.toString.startsWith "_dup_" then continue
      if ← isProp ldecl.type then
        idx := idx + 1
        arr := arr.push (Name.mkSimple s!"_dup_{idx}", ldecl.type, ldecl.toExpr)
    return arr
  for (nm, ty, val) in hyps do
    let goal ← getMainGoal
    let goal1 ← goal.assert nm ty val
    let (_, goal2) ← goal1.intro1P
    replaceMainGoal [goal2]

/-- Project `.valid` and `.nonEmpty` proofs for any refinement/wrapper subexpressions in the goal. -/
elab "b2l_project_val_valid" : tactic => withMainContext do
  let tgt ← getMainTarget
  let env ← getEnv
  let subexprs := collectSubexprs tgt #[]
  let mut toAdd : Array (Name × Expr × Expr) := #[]
  let mut seenTypes : Array Expr := #[]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail && !ldecl.isAuxDecl then
      if ← isProp ldecl.type then
        seenTypes := seenTypes.push ldecl.type
  let mut idx : Nat := 0
  for sub in subexprs do
    if sub.hasLooseBVars then continue
    let ty ← try withReducible (whnf (← inferType sub)) catch _ => continue
    let some structName := ty.getAppFn.constName? | continue
    -- `Char` has a `.valid : UInt32.isValidChar` field unrelated to refinement structs.
    if structName == ``Char then continue
    for fieldName in #[`valid, `nonEmpty] do
      let projName := structName ++ fieldName
      if !env.contains projName then continue
      let pf? ← try some <$> mkProjection sub fieldName catch _ => pure none
      let some pf := pf? | continue
      let pfTy ← try inferType pf catch _ => continue
      if !(← isProp pfTy) then continue
      let mut dup := false
      for existing in seenTypes do
        if ← withReducible (isDefEq existing pfTy) then
          dup := true
          break
      if !dup then
        idx := idx + 1
        seenTypes := seenTypes.push pfTy
        toAdd := toAdd.push (Name.mkSimple s!"_b2l_proj_{idx}", pf, pfTy)
  if toAdd.isEmpty then failure
  let mut goal ← getMainGoal
  for (nm, pf, pfTy) in toAdd do
    let (_, goal') ← goal.note nm pf pfTy
    goal := goal'
  replaceMainGoal [goal]

/-- Try case-splitting on each small-inductive `fvar` or simple projection in the goal (smallest first),
    backtracking if `body` does not close all generated subgoals (preserving any sibling goals). -/
elab "b2l_try_cases_enum" body:tactic : tactic => withMainContext do
  let tgt ← getMainTarget
  let lctx ← getLCtx
  let subexprs := collectSubexprs tgt #[]
  let mut candidates : Array (Nat × Nat × Expr) := #[]
  let mut seenExprs : Array Expr := #[]
  for sub in subexprs do
    if sub.hasLooseBVars then continue
    let isSimpleProj :=
      match sub with
      | .proj _ _ (.fvar _) => true
      | .app (.const _ _) (.fvar _) => true
      | _ => false
    if !sub.isFVar && !isSimpleProj then continue
    if let .fvar fid := sub then
      if let some ldecl := lctx.find? fid then
        if ldecl.isLet then continue
    if seenExprs.any (· == sub) then continue
    let ty ← try inferType sub catch _ => continue
    let some nCtors ← smallInductiveCtorCount? ty | continue
    seenExprs := seenExprs.push sub
    candidates := candidates.push (nCtors, if sub.isFVar then 0 else 1, sub)
  if candidates.isEmpty then failure
  let sorted := candidates.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1
  let otherGoals := (← getGoals).tail!
  for (_, _, cand) in sorted do
    let saved ← saveState
    try
      let gs ←
        if let .fvar fid := cand then
          (← getMainGoal).cases fid
        else
          let (fids, g1) ← (← getMainGoal).generalize #[{ expr := cand, hName? := some (Name.mkSimple "_b2l_enumEq") }]
          let some fid := fids[0]? | failure
          g1.cases fid
      setGoals (gs.map (·.mvarId)).toList
      evalTactic (← `(tactic| all_goals ($body; done)))
      if (← getGoals).isEmpty then
        setGoals otherGoals
        return
    catch _ =>
      pure ()
    saved.restore
  failure

/-- Case-split on a nullary finite-enumeration `fvar` (non-`let`) appearing in the goal. -/
elab "b2l_cases_nullary_enum" : tactic => withMainContext do
  let tgt ← getMainTarget
  let lctx ← getLCtx
  let subexprs := collectSubexprs tgt #[]
  for sub in subexprs do
    if let .fvar fid := sub then
      if let some ldecl := lctx.find? fid then
        if ldecl.isLet then continue
      let ty ← try inferType sub catch _ => continue
      if ← isNullaryEnumType ty then
        let gs ← (← getMainGoal).cases fid
        replaceMainGoal (gs.map (·.mvarId)).toList
        return
  failure

/-- Try case-splitting on each `Option`-typed `fvar` scrutinized by `Option.elim` or `Option.getD`,
    backtracking if `body` does not close all generated subgoals (preserving any sibling goals). -/
elab "b2l_try_cases_opt" body:tactic : tactic => withMainContext do
  let tgt ← getMainTarget
  let lctx ← getLCtx
  let mut cands := collectOptionElimFVars lctx tgt #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
    if ← isProp ldecl.type then
      cands := collectOptionElimFVars lctx ldecl.type cands
  if cands.isEmpty then failure
  let otherGoals := (← getGoals).tail!
  for fid in cands do
    let saved ← saveState
    try
      let gs ← (← getMainGoal).cases fid
      setGoals (gs.map (·.mvarId)).toList
      evalTactic (← `(tactic| all_goals ($body; done)))
      if (← getGoals).isEmpty then
        setGoals otherGoals
        return
    catch _ =>
      pure ()
    saved.restore
  failure

/-- Case-split on an `Option`-typed `fvar` in the goal or referenced `let`/`Prop` context
    (preferring `Option <FiniteEnum>`, then `Option.getD`/`Option.isNone`/`Option.isSome` scrutinees). -/
elab "b2l_cases_any_opt" : tactic => withMainContext do
  let tgt ← getMainTarget
  let lctx ← getLCtx
  let mut enumOptFid : Option FVarId := none
  let mut getdOptFid : Option FVarId := none
  let mut anyOptFid : Option FVarId := none
  let mut scannedFVars : FVarIdSet := {}
  let mut worklist : Array Expr := #[tgt]
  for fid in collectFVarIds tgt {} do
    scannedFVars := scannedFVars.insert fid
    if let some ldecl := lctx.find? fid then
      if ldecl.isLet then
        if let some val := ldecl.value? then
          worklist := worklist.push val
  for ldecl in lctx do
    if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
    if ← isProp ldecl.type then
      worklist := worklist.push ldecl.type
  let mut wIdx : Nat := 0
  while wIdx < worklist.size do
    let e := worklist[wIdx]!
    wIdx := wIdx + 1
    let isTargetTgt := wIdx == 1
    for sub in collectSubexprs e #[] do
      if sub.isAppOf ``Option.getD || sub.isAppOf ``Option.isNone || sub.isAppOf ``Option.isSome then
        if let some (.fvar fid) := (sub.getAppArgs[1]? : Option Expr) then
          if let some ldecl := lctx.find? fid then
            if !ldecl.isLet && getdOptFid.isNone then
              getdOptFid := some fid
      if let .fvar fid := sub then
        if let some ldecl := lctx.find? fid then
          if ldecl.isLet then
            if !scannedFVars.contains fid then
              scannedFVars := scannedFVars.insert fid
              if let some val := ldecl.value? then
                worklist := worklist.push val
            continue
        if isTargetTgt then
          let ty ← try withReducible (whnf (← inferType sub)) catch _ => continue
          if ty.isAppOfArity ``Option 1 then
            let inner := ty.appArg!
            if ← isNullaryEnumType inner then
              enumOptFid := some fid
              break
            else if anyOptFid.isNone then
              anyOptFid := some fid
    if enumOptFid.isSome then break
  let some fid := enumOptFid <|> getdOptFid <|> anyOptFid | failure
  let gs ← (← getMainGoal).cases fid
  replaceMainGoal (gs.map (·.mvarId)).toList

/-- Run `decide` only when the goal target has no free variables (avoids `whnf` blowup on open terms). -/
elab "b2l_decide" : tactic => withMainContext do
  let tgt ← getMainTarget
  if tgt.hasFVar then failure
  evalTactic (← `(tactic| decide))

/-- Structural `simp_all only` closing trivial `Option`, `isIdentical`, `Bool`, and `Prop` identities
    without scanning Lean's global `@[simp]` database or zeta-expanding `let` bindings. -/
macro "b2l_simp_all_only_struct" : tactic =>
  `(tactic|
    (simp_all only [Bikeshed2Lean.isIdentical, Option.elim_some, Option.elim_none,
      Option.getD_some, Option.getD_none, Option.isNone_none, Option.isNone_some,
      Option.isSome_none, Option.isSome_some, Option.some_beq_some,
      Option.none_beq_some, Option.some_beq_none, Option.none_beq_none,
      beq_iff_eq, beq_self_eq_true, Option.some.injEq, reduceCtorEq, ite_true, ite_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.true_and, Bool.and_true,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      and_true, true_and, and_self, or_false, false_or, true_or, or_true,
      eq_self_iff_true, not_false_eq_true, not_true_eq_false, implies_true, imp_self,
      forall_const]; done))

/-- Unfold `@[b2l_pred]` / `@[b2l_refine]` / `@[b2l_inv]` constants from the goal target:
    first tries unfolding direct target defs on the target alone (zero `+zetaDelta`),
    then tries target-transitive `@[b2l_*]` unfolding before falling back to `simp_all +zetaDelta`. -/
elab "b2l_simp_goal_defs" : tactic => focus do
  let some predExt ← getSimpExtension? `b2l_pred | failure
  let some refExt ← getSimpExtension? `b2l_refine | failure
  let some invExt ← getSimpExtension? `b2l_inv | failure
  let predThms ← predExt.getTheorems
  let refThms ← refExt.getTheorems
  let invThms ← invExt.getTheorems
  let tgt0 ← getMainTarget
  let mut headDefs : Array Name := #[]
  for c in tgt0.getUsedConstants do
    if !headDefs.contains c then
      if predThms.isDeclToUnfold c || refThms.isDeclToUnfold c || invThms.isDeclToUnfold c then
        headDefs := headDefs.push c
  if !headDefs.isEmpty then
    let savedHead ← saveState
    let hIdents ← mkSimpIdents headDefs
    try
      evalTactic (← `(tactic| try simp only [Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none,
        Bikeshed2Lean.isIdentical, bne_iff_ne, $hIdents,*]))
      if (← getGoals).isEmpty then return
      evalTactic (← `(tactic|
        first
        | with_reducible exact True.intro
        | with_reducible exact rfl
        | with_reducible assumption
        | b2l_decide))
      if (← getGoals).isEmpty then return
    catch _ =>
      pure ()
    savedHead.restore
  let mut unfoldedAny := false
  for _ in [:2] do
    if (← getGoals).isEmpty then return
    let tgt ← getMainTarget
    let mut defs : Array Name := #[]
    for c in tgt.getUsedConstants do
      if !defs.contains c then
        if predThms.isDeclToUnfold c || refThms.isDeclToUnfold c || invThms.isDeclToUnfold c then
          defs := defs.push c
    if defs.isEmpty then break
    unfoldedAny := true
    let idents ← mkSimpIdents defs
    evalTactic (← `(tactic| (
      try dsimp only
      try simp +zetaDelta only [Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none,
        Bikeshed2Lean.isIdentical, bne_iff_ne, $idents,*] at *)))
    if (← getGoals).isEmpty then return
  if !unfoldedAny then failure
  evalTactic (← `(tactic|
    first
    | with_reducible exact True.intro
    | with_reducible exact rfl
    | with_reducible assumption
    | b2l_decide
    | (simp_all +zetaDelta; done)))

/-- Run `simp_all +zetaDelta only [...]` with scoped `@[b2l_*]` constants and structural lemmas (no global `@[simp]`).
    Flags (`0`/`1`): `usePred`, `useRefine`, `useInv`. -/
elab "b2l_simp_all_only_scoped" usePred:num useRefine:num useInv:num : tactic => do
  let names ← collectScopedB2lDefs (usePred.getNat != 0) (useRefine.getNat != 0) (useInv.getNat != 0)
  if names.isEmpty then failure
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic|
    (simp_all +zetaDelta only [$defs,*, Bikeshed2Lean.isIdentical, BEq.beq, bne, bne_iff_ne,
      Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none,
      Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some,
      Option.some_beq_some, Option.none_beq_some, Option.some_beq_none, Option.none_beq_none,
      beq_iff_eq, beq_self_eq_true, Option.some.injEq, reduceCtorEq, ite_true, ite_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.true_and, Bool.and_true,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      and_true, true_and, and_self, or_false, false_or, true_or, or_true,
      eq_self_iff_true, not_false_eq_true, not_true_eq_false, implies_true, imp_self,
      forall_const]; done)))

/-- Run `simp_all +zetaDelta` augmented only with scoped `@[b2l_*]` constants reachable from the goal and local context.
    Flags (`0`/`1`): `usePred`, `useRefine`, `useInv`, `includeEq`. -/
elab "b2l_simp_all_scoped" usePred:num useRefine:num useInv:num includeEq:num : tactic => do
  let names ← collectScopedB2lDefs (usePred.getNat != 0) (useRefine.getNat != 0) (useInv.getNat != 0)
  if names.isEmpty then failure
  let defs ← mkSimpIdents names
  if includeEq.getNat != 0 then
    evalTactic (← `(tactic| (simp_all +zetaDelta [Bikeshed2Lean.isIdentical, bne_iff_ne, $defs,*]; done)))
  else
    evalTactic (← `(tactic| (simp_all +zetaDelta [$defs,*]; done)))

/-- Run `try simp +zetaDelta [...] at *` only with scoped `@[b2l_*]` constants reachable from the goal and local context.
    Flags (`0`/`1`): `usePred`, `useRefine`, `useInv`. -/
elab "b2l_try_simp_at_star_scoped" usePred:num useRefine:num useInv:num : tactic => do
  let names ← collectScopedB2lDefs (usePred.getNat != 0) (useRefine.getNat != 0) (useInv.getNat != 0)
  if names.isEmpty then return
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic| (try simp +zetaDelta [$defs,*] at *)))

/-- Run `try simp +zetaDelta only [...] at *` with scoped `@[b2l_*]` constants plus string/list helpers.
    Flags (`0`/`1`): `usePred`, `useRefine`, `useInv`. -/
elab "b2l_try_simp_only_scoped" usePred:num useRefine:num useInv:num : tactic => do
  let names ← collectScopedB2lDefs (usePred.getNat != 0) (useRefine.getNat != 0) (useInv.getNat != 0)
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic|
    try simp +zetaDelta only [$defs,*, Bikeshed2Lean.isIdentical, bne_iff_ne,
      Bikeshed2Lean.StringLike.toChars_string, String.toList_append,
      String.toList_push, String.toList_singleton, String.toList_ofList,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at *))

/-- Run `simp only [...] at *` with scoped `@[b2l_pred]` constants and char helpers for character-level `omega` goals. -/
elab "b2l_simp_char_pred_scoped" : tactic => do
  let names ← collectScopedB2lDefs true false false
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic|
    simp only [$defs,*, Bikeshed2Lean.CharLike.toNat_char, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *))

/-- Fast character-level assertion discharge using target-and-linked `@[b2l_pred]` defs and `omega` without global `@[simp]` or `+zetaDelta`. -/
elab "b2l_simp_char_assert_only" : tactic => do
  let names ← collectGoalAndLinkedPropB2lDefs true true false 12
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic|
    (simp only [$defs,*, beq_iff_eq, bne_iff_ne,
      Bikeshed2Lean.CharLike.toNat_char, Bool.not_eq_true', Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at *;
     omega)))

/-- Shared subgoal closer for `b2l_try_cases_enum` arms. -/
macro "b2l_cases_enum_body" : tactic =>
  `(tactic|
    first
    | b2l_simp_all_only_struct
    | (simp_all +zetaDelta [BEq.beq, bne, Bikeshed2Lean.isIdentical]; done)
    | ((b2l_try_simp_at_star_scoped 1 0 0);
       (try simp_all +zetaDelta [BEq.beq, bne, Bikeshed2Lean.isIdentical]);
       (try omega); done)
    | ((b2l_try_simp_at_star_scoped 1 1 0);
       (try simp_all +zetaDelta [BEq.beq, bne, Bikeshed2Lean.isIdentical]);
       (try omega); done))

/-- Fast path for universally quantified assertions (`∀ x, ...`): introduces binders and splits target enums immediately. -/
elab "b2l_forall_assert" : tactic => withMainContext do
  let tgt ← getMainTarget
  if !tgt.isForall then failure
  evalTactic (← `(tactic|
    (intro _ _
     b2l_try_cases_enum (
       first
       | b2l_simp_char_assert_only
       | b2l_cases_enum_body))))

/-- For any hypothesis `h : ∀ x, x ∈ l → P x` and any `hm : c ∈ l` in the local context,
    instantiate `h c hm` into the local context (used by `b2l_refine` for refinement widening). -/
elab "b2l_spec_all_mem" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut mems : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
    if ldecl.type.isAppOfArity ``Membership.mem 5 then
      let args := ldecl.type.getAppArgs
      mems := mems.push (args[4]!, ldecl.toExpr)
  if mems.isEmpty then failure
  let mut goal ← getMainGoal
  let mut added := false
  let mut idx : Nat := 0
  for ldecl in lctx do
    if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
    if !ldecl.type.isForall then continue
    for (elem, memPf) in mems do
      let pf := mkApp2 ldecl.toExpr elem memPf
      let ok ← try check pf; pure true catch _ => pure false
      if ok then
        let pfTy ← inferType pf
        idx := idx + 1
        let (_, goal') ← goal.note (Name.mkSimple s!"_b2l_spec_{idx}") pf pfTy
        goal := goal'
        added := true
  if !added then failure
  replaceMainGoal [goal]

/-- Unfold ONLY the head refinement predicate of the goal at `tgt` and relevant hypotheses (fast path for `b2l_refine`).
    Flag (`0`/`1`): `useZeta` enables `+zetaDelta` for local `let` ternaries. -/
elab "b2l_unfold_refine_head" useZeta:num : tactic => withMainContext do
  let tgt ← getMainTarget
  let some (_, lhs, _) := tgt.eq? | failure
  let some headName := lhs.getAppFn.constName? | failure
  if headName == ``List.all || headName == ``BEq.beq || headName == ``bne || headName == ``Bikeshed2Lean.isIdentical then
    failure
  let id := mkCIdent headName
  if useZeta.getNat != 0 then
    evalTactic (← `(tactic|
      try simp +zetaDelta only [$id:ident, Bikeshed2Lean.StringLike.toChars_string, String.toList_append,
        String.toList_push, String.toList_singleton, String.toList_ofList,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at *))
  else
    evalTactic (← `(tactic|
      try simp only [$id:ident, Bikeshed2Lean.StringLike.toChars_string, String.toList_append,
        String.toList_push, String.toList_singleton, String.toList_ofList,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at *))

/-- Run `body` on the focused main goal, restoring the pre-tactic goal state and raising a clean original-goal error on failure. -/
elab "b2l_with_clean_error" name:str body:tactic : tactic => do
  let saved ← saveState
  let origGoal ← getMainGoal
  try
    evalTactic (← `(tactic| focus ($body; done)))
  catch _ =>
    saved.restore
    throwTacticEx (Name.mkSimple name.getString) origGoal m!"could not discharge goal automatically"

/-- Simplify preservation goal using `Id.run`/`pure` and scoped `@[b2l_pred]` constants. -/
elab "b2l_preserves_simp_scoped" : tactic => do
  let names ← collectScopedB2lDefs true false false
  if names.isEmpty then failure
  let defs ← mkSimpIdents names
  evalTactic (← `(tactic| (simp_all +zetaDelta [Id.run, pure, Pure.pure, $defs,*]; done)))

end B2LTactics

/-- Discharge `Assert:` preconditions, mid-algorithm assertions, and `Option.get` proofs. -/
macro "b2l_assert" : tactic =>
  `(tactic|
    b2l_with_clean_error "b2l_assert" (
      first
      | with_reducible exact rfl
      | with_reducible exact True.intro
      | with_reducible assumption
      | (intro _; with_reducible exact rfl)
      | (with_reducible exact Or.inl rfl)
      | b2l_decide
      | (simp only [Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none];
         all_goals (first
           | with_reducible exact True.intro
           | with_reducible exact rfl
           | with_reducible assumption))
      | b2l_forall_assert
      | b2l_simp_goal_defs
      | b2l_simp_all_only_struct
      | (simp_all +zetaDelta; done)
      | (b2l_project_val_valid;
         first
         | b2l_simp_goal_defs
         | b2l_simp_all_only_struct
         | (simp_all +zetaDelta [Bikeshed2Lean.isIdentical, bne_iff_ne]; done)
         | b2l_simp_all_scoped 1 1 0 1)
      | (b2l_try_simp_only_scoped 1 0 0;
         split <;>
           first
           | b2l_simp_all_only_struct
           | (simp_all +zetaDelta [BEq.beq, bne, Bikeshed2Lean.isIdentical]; done)
           | (apply Classical.or_iff_not_imp_left.mpr; intro _;
              simp_all +zetaDelta [BEq.beq, bne, Bikeshed2Lean.isIdentical]; done))
      | ((try (intro _ _));
         b2l_try_cases_enum b2l_cases_enum_body)
      | b2l_try_cases_opt (
          first
          | with_reducible exact True.intro
          | with_reducible assumption
          | b2l_simp_all_only_struct
          | b2l_simp_goal_defs
          | (b2l_dup_prop_hyps; b2l_simp_all_only_scoped 1 0 1)
          | (b2l_dup_prop_hyps;
             b2l_try_simp_at_star_scoped 1 0 1;
             first
             | (simp_all +zetaDelta; done)
             | b2l_simp_all_scoped 1 0 1 0))
      | b2l_simp_all_only_scoped 1 0 1
      | (b2l_try_simp_only_scoped 1 0 1; simp_all +zetaDelta; done)
      | (b2l_dup_prop_hyps;
         b2l_try_simp_only_scoped 1 0 1;
         simp_all +zetaDelta; done)
      | (b2l_try_simp_only_scoped 1 1 0;
         (try split <;> simp_all +zetaDelta);
         (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta));
         done)
      | b2l_simp_all_scoped 1 0 1 1))

/-- Discharge unreachable sum-type match arms (`False.elim (by b2l_impossible)`). -/
macro "b2l_impossible" : tactic =>
  `(tactic|
    b2l_with_clean_error "b2l_impossible" (
      first
      | with_reducible contradiction
      | (simp_all +zetaDelta; done)
      | (b2l_dup_prop_hyps; b2l_try_simp_only_scoped 0 0 1; simp_all +zetaDelta; done)
      | (b2l_dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done)
      | b2l_simp_all_scoped 1 0 0 0
      | (b2l_dup_prop_hyps; b2l_try_simp_at_star_scoped 1 0 0; simp_all +zetaDelta; done)
      | (b2l_dup_prop_hyps; b2l_try_simp_at_star_scoped 1 0 1; simp_all +zetaDelta; done)
      | b2l_try_cases_opt (
          first
          | (simp_all +zetaDelta; done)
          | (b2l_dup_prop_hyps; b2l_try_simp_only_scoped 0 0 1; simp_all +zetaDelta; done)
          | (b2l_dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done)
          | (b2l_dup_prop_hyps; b2l_try_simp_at_star_scoped 1 0 1; simp_all +zetaDelta; done))))

/-- Discharge refinement and wrapper validity proofs (`⟨expr, by b2l_refine⟩`). -/
macro "b2l_refine" : tactic =>
  `(tactic|
    b2l_with_clean_error "b2l_refine" (
      first
      | with_reducible exact rfl
      | with_reducible assumption
      | b2l_decide
      | ((try b2l_project_val_valid);
         b2l_unfold_refine_head 0;
         repeat (first
           | with_reducible assumption
           | with_reducible exact rfl
           | b2l_decide
           | (apply And.intro)
           | (split <;> b2l_decide)
           | (with_reducible apply Bikeshed2Lean.all_drop; with_reducible assumption)
           | (apply Decidable.byContradiction; intro _b2l_notValid; simp_all; done));
         done)
      | ((try b2l_project_val_valid);
         b2l_try_simp_only_scoped 0 1 0;
         (try b2l_unfold_refine_head 1);
         repeat (first
           | with_reducible assumption
           | with_reducible exact rfl
           | b2l_decide
           | (apply And.intro)
           | (split <;> b2l_decide)
           | (with_reducible apply Bikeshed2Lean.all_drop; with_reducible assumption)
           | (rw [List.all_eq_true]; intro _b2l_c _b2l_mem;
              first
              | (have _b2l_bound := Bikeshed2Lean.natToDecList_toNat_le _ _b2l_c _b2l_mem;
                 b2l_simp_char_pred_scoped;
                 omega)
              | (cases Bikeshed2Lean.mem_replaceAt _ _ _ _b2l_mem with
                 | inl _b2l_inOrig =>
                   b2l_dup_prop_hyps
                   b2l_try_simp_only_scoped 0 1 0
                   (try rw [List.all_eq_true] at *)
                   simp_all
                 | inr _b2l_eq =>
                   subst _b2l_eq
                   first | decide | (simp_all +zetaDelta; done))
              | (b2l_simp_char_pred_scoped;
                 (try b2l_spec_all_mem);
                 first | omega | ((try simp_all); omega)))
           | (b2l_try_simp_at_star_scoped 1 1 0; (try simp_all +zetaDelta [Bikeshed2Lean.isIdentical, bne_iff_ne]); first | done | b2l_decide)
           | (apply Decidable.byContradiction; intro _b2l_notValid; simp_all; done)
           | b2l_simp_all_scoped 1 1 0 1);
         done)))

/-- Discharge `termination_by` / `decreasing_by` obligations. -/
macro "b2l_decreases" : tactic =>
  `(tactic|
    all_goals (first
      | omega
      | ((try simp_all +zetaDelta); (try omega); done)
      | ((try dsimp +zetaDelta at *); (try omega); done)
      | ((try simp_all +zetaDelta [Option.isSome_iff_ne_none]); (try (split <;> simp_all)); (try omega); done)))

/-- Discharge `ParseM` `boundProof` loop-invariant arithmetic obligations. -/
macro "b2l_bound" : tactic =>
  `(tactic| first | omega | ((try simp_all +zetaDelta); (try omega); done))

/-- Discharge auto-emitted `mut-self` predicate preservation lemmas. -/
macro "b2l_preserves" : tactic =>
  `(tactic|
    repeat (first
      | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure]; done))
      | (focus b2l_preserves_simp_scoped)
      | (focus split)))

/-- Fast helper closing an individual state-machine init subgoal without hitting Lean's global `@[simp]` database. -/
macro "b2l_sm_init_fast" : tactic =>
  `(tactic|
    first
    | with_reducible exact rfl
    | with_reducible exact True.intro
    | with_reducible assumption
    | b2l_simp_all_only_struct
    | b2l_simp_all_only_scoped 1 0 0)

/-- Full helper closing a state-machine init subgoal, falling back to global `simp_all` and `decide` only when needed. -/
macro "b2l_sm_init_full" : tactic =>
  `(tactic|
    first
    | b2l_sm_init_fast
    | (simp_all +zetaDelta; done)
    | b2l_simp_all_scoped 1 0 0 0
    | b2l_simp_all_scoped 1 1 0 0
    | b2l_simp_all_scoped 1 1 1 0
    | b2l_decide)

/-- Discharge `runStateMachineInv`'s initial state-invariant precondition (`initProof`). -/
macro "b2l_sm_init" : tactic =>
  `(tactic|
    b2l_with_clean_error "b2l_sm_init" (
      (try dsimp only);
      first
      | b2l_sm_init_fast
      | ((b2l_cases_any_opt <;> try b2l_cases_nullary_enum);
         all_goals (first
           | b2l_sm_init_fast
           | (b2l_cases_any_opt <;>
              all_goals (first
                | b2l_sm_init_fast
                | (b2l_cases_any_opt <;> all_goals b2l_sm_init_full)
                | b2l_sm_init_full))
           | b2l_sm_init_full))
      | b2l_sm_init_full))

end
