Theory CL3_Model_Env_BlockLfpTup_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetModel_Ops_3 CLT_SetModel_Ops
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeFam_mem_mkPisAV  Model_Env_BlockLfpTup.lean:36 *)
Theorem CL_Model_holeFam_mem_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (rho:num -> 'V) (B:CL_Term_Term) (g:'V list -> 'V).
       (!(vs:'V list).
          CL_Semantics_SpineFit L rho ab vs ==>
          L.Mem (g vs) (CL_Semantics_interp L (CL_Semantics_consList vs rho) B)) ==>
       (!(vs:'V list).
          CL_Semantics_SpineFit L rho ab vs ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList vs rho) B)) ==>
       L.Mem (CL_Model_holeFam L rho ab g) (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab B)))
Proof
  gen_tac >> disch_tac >> Induct_on `ab`
  >- (simp [CL_Model_holeFam_def, CL_Semantics_mkPisAV_def] >>
      rpt strip_tac >>
      qpat_x_assum `!vs. _ ==> L.Mem (g vs) _` (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
  >> simp [CL_Model_holeFam_def, CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi]
  >> rpt gen_tac >> rpt disch_tac
  >> irule CL_SetModel_lamV_mem >> simp [] >> conj_tac
  >- (rpt strip_tac >> Cases_on `ab`
      >- (qpat_x_assum `!vs. _ ==> CL_SetTheory_IsTy L _` (qspec_then `[x]` mp_tac) >>
          simp [CL_Semantics_mkPisAV_def, CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
      >> simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi, CL_SetModel_IsTy_piV])
  >> rpt strip_tac >> first_x_assum irule >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!vs. _ ==> CL_SetTheory_IsTy L _` (qspec_then `x::vs` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
  >> rpt strip_tac >>
  qpat_x_assum `!vs. _ ==> L.Mem (g vs) _` (qspec_then `x::vs` mp_tac) >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

Theorem blockLfpTup_consList_add[local]:
  !bs rho i. CL_Semantics_consList bs rho (i + LENGTH bs) = rho i
Proof
  Induct >> simp [CL_Semantics_consList_def]
  >> rpt gen_tac
  >> first_x_assum (qspecl_then [`CL_Semantics_cons h rho`, `SUC i`] mp_tac)
  >> simp [ADD_CLAUSES, CL_Semantics_cons_def]
QED

Theorem blockLfpTup_consList_EL[local]:
  !bs rho t. t < LENGTH bs ==>
    CL_Semantics_consList bs rho (LENGTH bs - 1 - t) = EL t bs
Proof
  Induct >> simp [CL_Semantics_consList_def]
  >> rpt gen_tac >> Cases_on `t`
  >- (qspecl_then [`bs`, `CL_Semantics_cons h rho`, `0`] mp_tac blockLfpTup_consList_add
      >> simp [CL_Semantics_cons_def])
  >> first_x_assum (qspecl_then [`CL_Semantics_cons h rho`, `n`] mp_tac)
  >> simp [ADD1, ADD_COMM, SUB_RIGHT_SUB]
QED

(* Lean: ConLeche.Model.LfpDatum.frame_hole  Model_Env_BlockLfpTup.lean:61 *)
Theorem CL_Model_LfpDatum_frame_hole:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (t:num).
       t < D.k ==>
       CL_Model_LfpDatum_frame L D psi rhop X (D.k - 1 - t) = CL_Model_LfpDatum_holeVal L D psi rhop X t)
Proof
  rpt strip_tac
  >> simp [CL_Model_LfpDatum_frame_def]
  >> qspecl_then [`MAP (CL_Model_LfpDatum_holeVal L D psi rhop X) (COUNT_LIST D.k)`,
                  `rhop`, `t`] mp_tac blockLfpTup_consList_EL
  >> simp [LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

(* Lean: ConLeche.Model.LfpDatum.frame_param  Model_Env_BlockLfpTup.lean:72 *)
Theorem CL_Model_LfpDatum_frame_param:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (i:num).
       CL_Model_LfpDatum_frame L D psi rhop X (i + D.k) = rhop i)
Proof
  rpt strip_tac
  >> qspecl_then [`MAP (CL_Model_LfpDatum_holeVal L D psi rhop X) (COUNT_LIST D.k)`,
                  `rhop`, `i`] mp_tac blockLfpTup_consList_add
  >> simp [CL_Model_LfpDatum_frame_def, LENGTH_COUNT_LIST]
QED
