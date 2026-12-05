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

/-- Compiled from `cross-spec-imports001.bs`:L27 (`#hex-or-dash`). -/
def isHexOrDash (c : Char) : Bool :=
  UpstreamCore.isHexCp c || c == '-'

/-- Compiled from `cross-spec-imports001.bs`:L30 (`#clip-record`). -/
def clipRecord (rec : UpstreamCore.UpRecord) : String :=
  (ExtCodec.clip rec.label rec.limit)

end SynthCross

end
