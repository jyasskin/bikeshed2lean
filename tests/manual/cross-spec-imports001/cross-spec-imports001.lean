module

public import Bikeshed2Lean
public import UpstreamCore
public import ExtCodec

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `cross-spec-imports001.bs`.
-/

@[expose] public section

namespace SynthCross

open Bikeshed2Lean

/-- Compiled from `cross-spec-imports001.bs`:L45 (`#hex-or-dash`). -/
@[b2l_pred] def isHexOrDash (char : Char) : Bool :=
  UpstreamCore.isHexCp char || char == '-'

/-- Compiled from `cross-spec-imports001.bs`:L48 (`#clip-record`). -/
def clipRecord (rec_ : UpstreamCore.UpRecord) : String := Id.run do
  return (ExtCodec.clip rec_.label rec_.limit)

end SynthCross

end
