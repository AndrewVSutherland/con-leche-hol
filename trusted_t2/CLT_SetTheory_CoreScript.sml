Theory CLT_SetTheory_Core
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Equinumerous  ConLeche/SetTheory/Core.lean:62-74 *)
Definition CL_Equinumerous_def:
  CL_Equinumerous (mem:'V -> 'V -> bool) (y:'V) (u:'V) <=>
    ?f.
      (!z. mem z y ==> mem (f z) u) /\
      (!z z'. mem z y ==> mem z' y ==> f z = f z' ==> z = z') /\
      (!w. mem w u ==> (?z. mem z y /\ f z = w))
End

(* Lean: ConLeche.IsTGUniverse  ConLeche/SetTheory/Core.lean:76-93 *)
Definition CL_IsTGUniverse_def:
  CL_IsTGUniverse mem u <=>
    (!y z. mem y u ==> mem z y ==> mem z u) /\
    (!y z. mem y u ==> (!w. mem w z ==> mem w y) ==> mem z u) /\
    (!y. mem y u ==> (?p. mem p u /\ (!z. (!w. mem w z ==> mem w y) ==> mem z p))) /\
    (!y. (!w. mem w y ==> mem w u) ==> CL_Equinumerous mem y u \/ mem y u)
End

(* Lean: ConLeche.SetTheory  ConLeche/SetTheory/Core.lean:95-133 *)
Datatype:
  CL_SetTheory_ops = <|
    Mem : 'V -> 'V -> bool ;
    upair : 'V -> 'V -> 'V ;
    sUnion : 'V -> 'V ;
    power : 'V -> 'V ;
    image : ('V -> 'V) -> 'V -> 'V ;
    univChain : num -> 'V
  |>
End

(* Lean: ConLeche.SetTheory  ConLeche/SetTheory/Core.lean:95-133 *)
Definition CL_SetTheory_def:
  CL_SetTheory L <=>
    (!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y) /\
    (!z a b. L.Mem z (L.upair a b) <=> z = a \/ z = b) /\
    (!z x. L.Mem z (L.sUnion x) <=> (?y. L.Mem y x /\ L.Mem z y)) /\
    (!z x. L.Mem z (L.power x) <=> (!w. L.Mem w z ==> L.Mem w x)) /\
    (!x. (?y. L.Mem y x) ==> (?y. L.Mem y x /\ ~(?z. L.Mem z y /\ L.Mem z x))) /\
    (!f a z. L.Mem z (L.image f a) <=> (?w. L.Mem w a /\ z = f w)) /\
    (!n. L.Mem (L.univChain n) (L.univChain (n + 1))) /\
    (!n. CL_IsTGUniverse L.Mem (L.univChain n))
End

(* Lean: ConLeche.SetTheory.Subset  ConLeche/SetTheory/Core.lean:141-142 *)
Definition CL_SetTheory_Subset_def:
  CL_SetTheory_Subset L x y <=> !z. L.Mem z x ==> L.Mem z y
End
