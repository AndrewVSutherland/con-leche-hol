Theory Frag_Univ_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Univ_1

(* Lean: Fragment.UnivLib.famUnion_mem_univ  Univ.lean:192 *)
Theorem UnivLib_famUnion_mem_univ:
  !L n A FF. UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    (!a. L.Mem a A ==> L.Mem (FF a) (L.univv n)) ==>
    L.Mem (UnivLib_famUnion L A FF) (L.univv n)
Proof
  rw[UnivLib_def, UnivLib_famUnion_def] >>
  qpat_x_assum `!n x. _ ==> _ ==> L.Mem (L.sUnion x) _` irule >>
  simp[] >>
  qpat_x_assum `!n f A. _ ==> _ ==> _ ==> L.Mem (L.image f A) _` irule >>
  simp[]
QED

(* Lean: Fragment.UnivLib.famUnion_congr  Univ.lean:196 *)
Theorem UnivLib_famUnion_congr:
  !L A FF G. UnivLib L ==> (!a. L.Mem a A ==> FF a = G a) ==>
    UnivLib_famUnion L A FF = UnivLib_famUnion L A G
Proof
  rw[UnivLib_famUnion_def, UnivLib_def, SetLib_def] >> AP_TERM_TAC >>
  qpat_x_assum `!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y` irule >>
  qpat_x_assum `!f A z. L.Mem z (L.image f A) <=> _` (fn th => simp[th]) >>
  metis_tac[]
QED

(* Lean: Fragment.UnivLib.idx  Univ.lean:203 *)
Definition UnivLib_idx_def:
  UnivLib_idx (L : 'V lib) z =
    if (?k. L.nat k = z) then (@k. L.nat k = z) else 0
End

(* Lean: Fragment.UnivLib.idx_nat  Univ.lean:206 *)
Theorem UnivLib_idx_nat:
  !L k. UnivLib L ==> UnivLib_idx L (L.nat k) = k
Proof
  rw[UnivLib_def] >>
  simp[UnivLib_idx_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* Lean: Fragment.UnivLib.natUnion  Univ.lean:212 *)
Definition UnivLib_natUnion_def:
  UnivLib_natUnion (L : 'V lib) FF =
    UnivLib_famUnion L L.omega (\z. FF (UnivLib_idx L z))
End

(* Lean: Fragment.UnivLib.mem_natUnion  Univ.lean:217 *)
Theorem UnivLib_mem_natUnion:
  !L FF z. UnivLib L ==>
    (L.Mem z (UnivLib_natUnion L FF) <=> ?k. L.Mem z (FF k))
Proof
  rpt gen_tac >> strip_tac >>
  `!w. UnivLib_idx L (L.nat w) = w` by simp[UnivLib_idx_nat] >>
  fs[UnivLib_def] >>
  qpat_x_assum `!z x. L.Mem z (L.sUnion x) <=> _` (fn th =>
    simp[UnivLib_natUnion_def, UnivLib_famUnion_def, th]) >>
  qpat_x_assum `!f A z. L.Mem z (L.image f A) <=> _` (fn th => simp[th]) >>
  qpat_x_assum `!z. L.Mem z L.omega <=> _` (fn th => simp[th]) >>
  metis_tac[]
QED

(* Lean: Fragment.UnivLib.natUnion_mem_univ  Univ.lean:226 *)
Theorem UnivLib_natUnion_mem_univ:
  !L n FF. UnivLib L ==> n <> 0 ==> (!k. L.Mem (FF k) (L.univv n)) ==>
    L.Mem (UnivLib_natUnion L FF) (L.univv n)
Proof
  rw[UnivLib_natUnion_def] >>
  irule UnivLib_famUnion_mem_univ >> simp[] >> fs[UnivLib_def]
QED
