Theory Frag_Univ_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5

val classLaws = map DISCH_ALL o CONJUNCTS o UNDISCH o #1 o EQ_IMP_RULE o SPEC_ALL
val setLaws = classLaws SetLib_def
val univLaws = classLaws UnivLib_def
val set_ext = List.nth (setLaws, 0)
val set_mem_sep = List.nth (setLaws, 1)
val set_mem_one = List.nth (setLaws, 2)
val set_mem_univ_zero = List.nth (setLaws, 3)
val set_univ_mono = List.nth (setLaws, 5)
val univ_set = List.nth (univLaws, 0)
val univ_mem_upair = List.nth (univLaws, 1)
val univ_mem_sUnion = List.nth (univLaws, 2)
val univ_mem_image = List.nth (univLaws, 4)
val univ_upair_mem = List.nth (univLaws, 8)
val univ_sUnion_mem = List.nth (univLaws, 9)

(* Lean: Fragment.SetLib.Sub  Univ.lean:94 *)
Definition SetLib_Sub_def:
  SetLib_Sub (L : 'V lib) A B <=> !x. L.Mem x A ==> L.Mem x B
End

(* Lean: Fragment.SetLib.Sub.refl  Univ.lean:99 *)
Theorem SetLib_Sub_refl:
  !L A. SetLib L ==> SetLib_Sub L A A
Proof
  simp[SetLib_Sub_def]
QED

(* Lean: Fragment.SetLib.Sub.trans  Univ.lean:101 *)
Theorem SetLib_Sub_trans:
  !L A B CC. SetLib L ==> SetLib_Sub L A B ==> SetLib_Sub L B CC ==>
    SetLib_Sub L A CC
Proof
  simp[SetLib_Sub_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.Sub.antisymm  Univ.lean:103 *)
Theorem SetLib_Sub_antisymm:
  !L A B. SetLib L ==> SetLib_Sub L A B ==> SetLib_Sub L B A ==> A = B
Proof
  rw[SetLib_Sub_def] >> drule_then irule set_ext >> metis_tac[]
QED

(* Lean: Fragment.SetLib.sep_sub  Univ.lean:105 *)
Theorem SetLib_sep_sub:
  !L A P. SetLib L ==> SetLib_Sub L (L.sep A P) A
Proof
  simp[SetLib_Sub_def, set_mem_sep]
QED

(* Lean: Fragment.UnivLib.one_mem_univ  Univ.lean:127 *)
Theorem UnivLib_one_mem_univ:
  !L n. UnivLib L ==> L.Mem L.one (L.univv n)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[univ_set] >>
  `L.Mem L.one (L.univv 0)` by simp[set_mem_univ_zero, set_mem_one] >>
  metis_tac[set_univ_mono, arithmeticTheory.ZERO_LESS_EQ]
QED

(* Lean: Fragment.UnivLib.empty  Univ.lean:130 *)
Definition UnivLib_empty_def:
  UnivLib_empty (L : 'V lib) = L.sep L.one (\x. F)
End

(* Lean: Fragment.UnivLib.not_mem_empty  Univ.lean:133 *)
Theorem UnivLib_not_mem_empty:
  !L z. UnivLib L ==> ~L.Mem z (UnivLib_empty L)
Proof
  simp[UnivLib_empty_def, univ_set, set_mem_sep]
QED

(* Lean: Fragment.UnivLib.empty_sub  Univ.lean:135 *)
Theorem UnivLib_empty_sub:
  !L A. UnivLib L ==> SetLib_Sub L (UnivLib_empty L) A
Proof
  simp[SetLib_Sub_def, UnivLib_not_mem_empty]
QED

(* Lean: Fragment.UnivLib.empty_mem_univ  Univ.lean:137 *)
Theorem UnivLib_empty_mem_univ:
  !L n. UnivLib L ==> L.Mem (UnivLib_empty L) (L.univv n)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[univ_set] >>
  `L.Mem (UnivLib_empty L) (L.univv 0)` by
    simp[set_mem_univ_zero, UnivLib_not_mem_empty] >>
  metis_tac[set_univ_mono, arithmeticTheory.ZERO_LESS_EQ]
QED

(* Lean: Fragment.UnivLib.sing  Univ.lean:142 *)
Definition UnivLib_sing_def:
  UnivLib_sing (L : 'V lib) a = L.upair a a
End

(* Lean: Fragment.UnivLib.mem_sing  Univ.lean:145 *)
Theorem UnivLib_mem_sing:
  !L z a. UnivLib L ==> (L.Mem z (UnivLib_sing L a) <=> z = a)
Proof
  simp[UnivLib_sing_def, univ_mem_upair]
QED

(* Lean: Fragment.UnivLib.sing_mem_univ  Univ.lean:148 *)
Theorem UnivLib_sing_mem_univ:
  !L n a. UnivLib L ==> n <> 0 ==> L.Mem a (L.univv n) ==>
    L.Mem (UnivLib_sing L a) (L.univv n)
Proof
  simp[UnivLib_sing_def, univ_upair_mem]
QED

(* Lean: Fragment.UnivLib.binUnion  Univ.lean:151 *)
Definition UnivLib_binUnion_def:
  UnivLib_binUnion (L : 'V lib) x y = L.sUnion (L.upair x y)
End

(* Lean: Fragment.UnivLib.mem_binUnion  Univ.lean:154 *)
Theorem UnivLib_mem_binUnion:
  !L z x y. UnivLib L ==>
    (L.Mem z (UnivLib_binUnion L x y) <=> L.Mem z x \/ L.Mem z y)
Proof
  rw[UnivLib_binUnion_def, univ_mem_sUnion, univ_mem_upair] >> metis_tac[]
QED

(* Lean: Fragment.UnivLib.binUnion_mem_univ  Univ.lean:166 *)
Theorem UnivLib_binUnion_mem_univ:
  !L n x y. UnivLib L ==> n <> 0 ==> L.Mem x (L.univv n) ==>
    L.Mem y (L.univv n) ==> L.Mem (UnivLib_binUnion L x y) (L.univv n)
Proof
  metis_tac[UnivLib_binUnion_def, univ_upair_mem, univ_sUnion_mem]
QED

(* Lean: Fragment.UnivLib.image_congr  Univ.lean:169 *)
Theorem UnivLib_image_congr:
  !L A f g. UnivLib L ==> (!a. L.Mem a A ==> f a = g a) ==>
    L.image f A = L.image g A
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[univ_set] >>
  drule_then irule set_ext >>
  simp[univ_mem_image] >> metis_tac[]
QED

(* Lean: Fragment.UnivLib.famUnion  Univ.lean:177 *)
Definition UnivLib_famUnion_def:
  UnivLib_famUnion (L : 'V lib) A FF = L.sUnion (L.image FF A)
End

(* Lean: Fragment.UnivLib.mem_famUnion  Univ.lean:182 *)
Theorem UnivLib_mem_famUnion:
  !L A z FF. UnivLib L ==>
    (L.Mem z (UnivLib_famUnion L A FF) <=> ?a. L.Mem a A /\ L.Mem z (FF a))
Proof
  rw[UnivLib_famUnion_def, univ_mem_sUnion, univ_mem_image] >> metis_tac[]
QED
