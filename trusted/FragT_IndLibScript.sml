Theory FragT_IndLib
Ancestors list arithmetic FragT_Univ

(* Lean: Fragment.IndLib  whitepaper/Fragment/IndLib.lean:47-68 *)
Definition IndLib_def:
  IndLib (L : 'V lib) <=>
    UnivLib L /\
    (!xs ys. L.tuple xs = L.tuple ys ==> xs = ys) /\
    (!n xs. n <> 0 ==> (!x. MEM x xs ==> L.Mem x (L.univv n)) ==> L.Mem (L.tuple xs) (L.univv n)) /\
    (!i j x y. L.tag i x = L.tag j y ==> i = j /\ x = y) /\
    (!n i x. n <> 0 ==> L.Mem x (L.univv n) ==> L.Mem (L.tag i x) (L.univv n)) /\
    (!i x. L.tag i x <> L.pt) /\
    (!i x. ~ L.Mem (L.tag i x) L.pt)
End
