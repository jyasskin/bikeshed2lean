module

@[expose] public section

namespace UpstreamCore

def isHexCp (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

structure UpRecord where
  label : String := ""
  limit : Nat := 0
  deriving DecidableEq, Repr

end UpstreamCore

end
