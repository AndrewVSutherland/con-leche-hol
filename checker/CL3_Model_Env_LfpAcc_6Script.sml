Theory CL3_Model_Env_LfpAcc_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_TypeU
  CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Tg
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2 CL3_SetModel_Access_1
  CL3_SetModel_Access_3 CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
  CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem lfpAcc_reverse_index[local]:
  !k t:num. t < k ==> k - 1 - (k - 1 - t) = t
Proof
  intLib.ARITH_TAC
QED

Theorem lfpAcc_sub[local]:
  !k t:num. k - 1 - t = k - (t + 1)
Proof
  intLib.ARITH_TAC
QED

val lfpAcc_frame_hole = REWRITE_RULE [lfpAcc_sub] CL_Model_LfpDatum_frame_hole;

Theorem lfpAcc_fit_frame[local]:
  !L D psi rhop X t vs.
    CL_SetTheory L /\ t < D.k /\ CL_Semantics_SpineFit L rhop (D.ids t psi) vs ==>
    FOLDL (CL_SetTheory_app L)
      (CL_Model_LfpDatum_frame L D psi rhop X (D.k - (t + 1))) vs =
    CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) vs)
Proof
  rw [lfpAcc_frame_hole, CL_Model_LfpDatum_holeVal_def,
      CL_Model_holeFam_app]
QED

(* Lean: ConLeche.Model.LfpDatum.inTup_occOf  Model_Env_LfpAcc.lean:140 *)
Theorem CL_Model_LfpDatum_inTup_occOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum).
       D.k <= D.N ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (oo:num # ('V list # 'V)).
          CL_Semantics_Adm (CL_Model_LfpDatum_MemberQ D psi) oo ==>
          CL_Semantics_SpineFit L rhop (D.ids (D.k - 1 - FST oo) psi) (FST (SND oo)) ==>
          CL_Semantics_Holds L (CL_Model_LfpDatum_frame L D psi rhop X) oo ==>
          CL_SetTheory_InTup L D.N (CL_Model_LfpDatum_idx L D psi rhop) X
            (CL_Model_LfpDatum_occOf L D psi oo)))
Proof
  rpt strip_tac >> PairCases_on `oo` >>
  fs [CL_Semantics_Adm_def, CL_Model_LfpDatum_MemberQ_def] >>
  gvs [CL_Semantics_Holds_def, CL_SetTheory_InTup_def,
       CL_Model_LfpDatum_occOf_def, lfpAcc_reverse_index] >>
  fs [lfpAcc_fit_frame, CL_Model_LfpDatum_idx_def] >>
  `t < D.N` by intLib.ARITH_TAC >>
  metis_tac [CL_Semantics_tupW_mem, lfpAcc_fit_frame]
QED

(* Lean: ConLeche.Model.LfpDatum.holds_of_inTup  Model_Env_LfpAcc.lean:158 *)
Theorem CL_Model_LfpDatum_holds_of_inTup:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X':num -> 'V) (oo:num # ('V list # 'V)).
       CL_Semantics_Adm (CL_Model_LfpDatum_MemberQ D psi) oo ==>
       CL_Semantics_SpineFit L rhop (D.ids (D.k - 1 - FST oo) psi) (FST (SND oo)) ==>
       CL_SetTheory_InTup L D.N (CL_Model_LfpDatum_idx L D psi rhop) X' (CL_Model_LfpDatum_occOf L D psi oo) ==>
       CL_Semantics_Holds L (CL_Model_LfpDatum_frame L D psi rhop X') oo)
Proof
  rpt strip_tac >> PairCases_on `oo` >>
  fs [CL_Semantics_Adm_def, CL_Model_LfpDatum_MemberQ_def] >>
  gvs [CL_Semantics_Holds_def, CL_SetTheory_InTup_def,
       CL_Model_LfpDatum_occOf_def, lfpAcc_reverse_index] >>
  fs [lfpAcc_fit_frame]
QED

Theorem lfpAcc_fit_strictU[local]:
  !L D psi rhop X t vs.
    CL_SetTheory L /\ t < D.N /\
    CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X /\
    CL_Semantics_SpineFit L rhop (D.ids t psi) vs ==>
    L.Mem (CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) vs))
      (CL_SetTheory_strictU L (D.w psi))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_Model_LfpDatum_idx_def] >>
  metis_tac [CL_SetTheory_famSpace_app, CL_Semantics_tupW_mem]
QED

Theorem lfpAcc_fit_ne_pt[local]:
  !L D psi rhop X t.
    CL_SetTheory L /\ t < D.N /\
    CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
    !vs. CL_Semantics_SpineFit L rhop (D.ids t psi) vs ==>
      CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) vs) <> CL_SetTheory_pt L
Proof
  metis_tac [lfpAcc_fit_strictU, CL_SetTheory_IsTy_of_mem_strictU, CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.Model.LfpDatum.holds_of_nofit  Model_Env_LfpAcc.lean:177 *)
Theorem CL_Model_LfpDatum_holds_of_nofit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (X':num -> 'V).
       CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
       CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X' ==>
       D.k <= D.N ==>
       (!(oo:num # ('V list # 'V)).
          CL_Semantics_Adm (CL_Model_LfpDatum_MemberQ D psi) oo ==>
          ~CL_Semantics_SpineFit L rhop (D.ids (D.k - 1 - FST oo) psi) (FST (SND oo)) ==>
          CL_Semantics_Holds L (CL_Model_LfpDatum_frame L D psi rhop X) oo ==>
          CL_Semantics_Holds L (CL_Model_LfpDatum_frame L D psi rhop X') oo))
Proof
  rpt strip_tac >> PairCases_on `oo` >>
  fs [CL_Semantics_Adm_def, CL_Model_LfpDatum_MemberQ_def] >>
  gvs [CL_Semantics_Holds_def, lfpAcc_reverse_index,
       lfpAcc_frame_hole, CL_Model_LfpDatum_holeVal_def] >>
  `t < D.N` by intLib.ARITH_TAC >>
  drule_then (qspecl_then [`rhop`, `D.ids t psi`, `oo1`,
      `\ws. CL_SetTheory_app L (X' t) (CL_Semantics_tupW L (D.u t psi) ws)`,
      `\ws. CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) ws)`] mp_tac)
    CL_Model_holeFam_foldl_nofit >>
  simp [] >>
  metis_tac [lfpAcc_fit_ne_pt]
QED

(* Lean: ConLeche.Model.LfpDatum.accRel_ptFree  Model_Env_LfpAcc.lean:202 *)
Theorem CL_Model_LfpDatum_accRel_ptFree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum).
       D.k <= D.N ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          D.w psi <> 0 ==>
          CL_Semantics_PtFreeOn L (CL_Model_LfpDatum_MemberQ D psi) (CL_Model_LfpDatum_accRel L D psi rhop)))
Proof
  rw [CL_Semantics_PtFreeOn_def, CL_Model_LfpDatum_accRel_def,
      CL_Model_LfpDatum_MemberQ_def] >>
  `t < D.N` by intLib.ARITH_TAC >>
  fs [lfpAcc_sub, lfpAcc_frame_hole, CL_Model_LfpDatum_holeVal_def] >>
  drule_then (qspecl_then [`rhop`, `D.ids t psi`, `vs`,
      `\ws. CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) ws)`] mp_tac)
    CL_Model_holeFam_foldl_full >>
  simp [] >> strip_tac
  >- (`L.Mem (CL_SetTheory_app L (X t) (CL_Semantics_tupW L (D.u t psi) vs))
          (CL_SetTheory_strictU L (D.w psi))` by metis_tac [lfpAcc_fit_strictU] >>
      gvs [CL_SetTheory_mem_strictU_pos, CL_SetTheory_Strict_def])
  >> metis_tac [CL_SetTheory_not_mem_empty, CL_SetTheory_not_mem_self]
QED
