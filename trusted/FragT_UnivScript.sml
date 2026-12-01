Theory FragT_Univ
Ancestors list arithmetic FragT_Lib

(* Lean: Fragment.UnivLib  whitepaper/Fragment/Univ.lean:43-88 *)
Definition UnivLib_def:
  UnivLib (L : 'V lib) <=>
    SetLib L /\
    (!z a b. L.Mem z (L.upair a b) <=> z = a \/ z = b) /\
    (!z x. L.Mem z (L.sUnion x) <=> ?y. L.Mem y x /\ L.Mem z y) /\
    (!z x. L.Mem z (L.power x) <=> !w. L.Mem w z ==> L.Mem w x) /\
    (!f A z. L.Mem z (L.image f A) <=> ?w. L.Mem w A /\ z = f w) /\
    (!k l. L.nat k = L.nat l ==> k = l) /\
    (!z. L.Mem z L.omega <=> ?k. z = L.nat k) /\
    (!n A x. n <> 0 ==> L.Mem A (L.univv n) ==> L.Mem x A ==> L.Mem x (L.univv n)) /\
    (!n a b. n <> 0 ==> L.Mem a (L.univv n) ==> L.Mem b (L.univv n) ==>
       L.Mem (L.upair a b) (L.univv n)) /\
    (!n x. n <> 0 ==> L.Mem x (L.univv n) ==> L.Mem (L.sUnion x) (L.univv n)) /\
    (!n x. n <> 0 ==> L.Mem x (L.univv n) ==> L.Mem (L.power x) (L.univv n)) /\
    (!n f A. n <> 0 ==> L.Mem A (L.univv n) ==> (!a. L.Mem a A ==> L.Mem (f a) (L.univv n)) ==>
       L.Mem (L.image f A) (L.univv n)) /\
    (!n. n <> 0 ==> L.Mem L.omega (L.univv n))
End
