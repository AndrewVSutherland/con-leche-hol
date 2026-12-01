Theory FragT_Lib
Ancestors list arithmetic FragT_Level

(* Lean: Fragment.SetLib  whitepaper/Fragment/Lib.lean:56-125 *)
Datatype:
  lib = <|
    Mem : 'V -> 'V -> bool ;
    sep : 'V -> ('V -> bool) -> 'V ;
    pt : 'V ;
    one : 'V ;
    univv : num -> 'V ;
    graph : ('V -> 'V) -> 'V -> 'V ;
    piSet : 'V -> ('V -> 'V) -> 'V ;
    app : 'V -> 'V -> 'V ;
    upair : 'V -> 'V -> 'V ;
    sUnion : 'V -> 'V ;
    power : 'V -> 'V ;
    image : ('V -> 'V) -> 'V -> 'V ;
    nat : num -> 'V ;
    omega : 'V ;
    tuple : 'V list -> 'V ;
    tag : num -> 'V -> 'V
  |>
End

(* Lean: Fragment.SetLib  whitepaper/Fragment/Lib.lean:56-125 *)
Definition SetLib_def:
  SetLib (L : 'V lib) <=>
    (!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y) /\
    (!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z) /\
    (!z. L.Mem z L.one <=> z = L.pt) /\
    (!TT. L.Mem TT (L.univv 0) <=> !z. L.Mem z TT ==> z = L.pt) /\
    (!n. L.Mem (L.univv n) (L.univv (n + 1))) /\
    (!m n x. m <= n ==> L.Mem x (L.univv m) ==> L.Mem x (L.univv n)) /\
    (!a. L.app L.pt a = L.pt) /\
    (!FF A a. L.Mem a A ==> L.app (L.graph FF A) a = FF a) /\
    (!FF A. L.graph FF A <> L.pt) /\
    (!FF FF' A. (!x. L.Mem x A ==> FF x = FF' x) ==> L.graph FF A = L.graph FF' A) /\
    (!A B B'. (!x. L.Mem x A ==> B x = B' x) ==> L.piSet A B = L.piSet A B') /\
    (!A FF B. (!x. L.Mem x A ==> L.Mem (FF x) (B x)) ==> L.Mem (L.graph FF A) (L.piSet A B)) /\
    (!A f a B. L.Mem f (L.piSet A B) ==> L.Mem a A ==> L.Mem (L.app f a) (B a)) /\
    (!A f B. L.Mem f (L.piSet A B) ==> L.graph (\x. L.app f x) A = f) /\
    (!FF FF' A A'. L.graph FF A = L.graph FF' A' ==> A = A') /\
    (!n A B. n <> 0 ==> L.Mem A (L.univv n) ==> (!x. L.Mem x A ==> L.Mem (B x) (L.univv n)) ==>
       L.Mem (L.piSet A B) (L.univv n)) /\
    (!n A P. L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)) /\
    ~ L.Mem L.pt (L.univv 0) /\
    (!x y. L.Mem x L.pt ==> L.Mem y L.pt ==> x = y) /\
    (!FF A. ~ L.Mem (L.graph FF A) L.pt)
End

(* Lean: Fragment.SetLib.truthVal  whitepaper/Fragment/Lib.lean:141-143 *)
Definition SetLib_truthVal_def:
  SetLib_truthVal (L : 'V lib) (P : bool) = L.sep L.one (\x. P)
End

(* Lean: Fragment.SetLib.piProp  whitepaper/Fragment/Lib.lean:190-196 *)
Definition SetLib_piProp_def:
  SetLib_piProp (L : 'V lib) (A : 'V) (B : 'V -> 'V) =
    SetLib_truthVal L (!x. L.Mem x A ==> B x = L.one)
End

(* Lean: Fragment.SetLib.piR  whitepaper/Fragment/Lib.lean:198-201 *)
Definition SetLib_piR_def:
  SetLib_piR (L : 'V lib) (p : bool) (A : 'V) (B : 'V -> 'V) =
    if p then SetLib_piProp L A B else L.piSet A B
End

(* Lean: Fragment.SetLib.lamR  whitepaper/Fragment/Lib.lean:203-205 *)
Definition SetLib_lamR_def:
  SetLib_lamR (L : 'V lib) (p : bool) (A : 'V) (FF : 'V -> 'V) =
    if p then L.pt else L.graph FF A
End

(* Lean: Fragment.SetLib.Strict  whitepaper/Fragment/Lib.lean:297-298 *)
Definition SetLib_Strict_def:
  SetLib_Strict (L : 'V lib) (X : 'V) <=> X <> L.pt /\ ~ L.Mem L.pt X
End

(* Lean: Fragment.SetLib.IsTy  whitepaper/Fragment/Lib.lean:300-301 *)
Definition SetLib_IsTy_def:
  SetLib_IsTy (L : 'V lib) (X : 'V) <=> L.Mem X (L.univv 0) \/ SetLib_Strict L X
End

(* Lean: Fragment.SetLib.typeU  whitepaper/Fragment/Lib.lean:303-305 *)
Definition SetLib_typeU_def:
  SetLib_typeU (L : 'V lib) (n : num) =
    if n = 0 then L.univv 0 else L.sep (L.univv n) (SetLib_IsTy L)
End

(* Lean: Fragment.SetLib.propB  whitepaper/Fragment/Lib.lean:516-517 *)
Definition SetLib_propB_def:
  SetLib_propB (L : 'V lib) (A : 'V) (B : 'V -> 'V) <=>
    !x. L.Mem x A ==> L.Mem (B x) (L.univv 0)
End

(* Lean: Fragment.SetLib.ptB  whitepaper/Fragment/Lib.lean:520-521 *)
Definition SetLib_ptB_def:
  SetLib_ptB (L : 'V lib) (A : 'V) (FF : 'V -> 'V) <=>
    !x. L.Mem x A ==> FF x = L.pt
End

(* Lean: Fragment.SetLib.piV  whitepaper/Fragment/Lib.lean:523-524 *)
Definition SetLib_piV_def:
  SetLib_piV (L : 'V lib) (A : 'V) (B : 'V -> 'V) = SetLib_piR L (SetLib_propB L A B) A B
End

(* Lean: Fragment.SetLib.lamV  whitepaper/Fragment/Lib.lean:526-527 *)
Definition SetLib_lamV_def:
  SetLib_lamV (L : 'V lib) (A : 'V) (FF : 'V -> 'V) = SetLib_lamR L (SetLib_ptB L A FF) A FF
End
