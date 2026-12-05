module

@[expose] public section

namespace ExtCodec

def clip (s : String) (limit : Nat) : String :=
  String.ofList (s.toList.take limit)

end ExtCodec

end
