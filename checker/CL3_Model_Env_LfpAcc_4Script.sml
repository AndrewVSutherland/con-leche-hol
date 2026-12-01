Theory CL3_Model_Env_LfpAcc_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Model_Env_BlockLfpTup_1
  CLT_Semantics_Interp CL3_Semantics_Tower_TowerKit_1
  CL3_Model_Env_BlockLfpTup_2 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.accRel_symm  Model_Env_LfpAcc.lean:115 *)
Theorem CL_Model_LfpDatum_accRel_symm:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_FrameRel_Symm (CL_Model_LfpDatum_accRel L D psi rhop))
Proof
  rw [CL_Semantics_FrameRel_Symm_def, CL_Model_LfpDatum_accRel_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpDatum.accRel_refl  Model_Env_LfpAcc.lean:119 *)
Theorem CL_Model_LfpDatum_accRel_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V).
       CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
       CL_Model_LfpDatum_accRel L D psi rhop (CL_Model_LfpDatum_frame L D psi rhop X)
         (CL_Model_LfpDatum_frame L D psi rhop X))
Proof
  rw [CL_Model_LfpDatum_accRel_def] >>
  qexistsl_tac [`X`, `X`] >> simp []
QED

Theorem lfpAcc_consList_param[local]:
  !xs (rho:num -> 'V) i.
    CL_Semantics_consList xs rho (i + LENGTH xs) = rho i
Proof
  Induct >- simp [CL_Semantics_consList_def] >>
  rw [CL_Semantics_consList_def] >>
  `i + SUC (LENGTH xs) = SUC i + LENGTH xs` by decide_tac >>
  pop_assum SUBST1_TAC >>
  simp [CL_Semantics_cons_def]
QED

Theorem lfpAcc_frame_param[local]:
  !L D psi rhop X i.
    CL_Model_LfpDatum_frame L D psi rhop X (i + D.k) = rhop i
Proof
  rw [CL_Model_LfpDatum_frame_def] >>
  `LENGTH (MAP (CL_Model_LfpDatum_holeVal L D psi rhop X)
     (COUNT_LIST D.k)) = D.k` by simp [LENGTH_COUNT_LIST] >>
  metis_tac [lfpAcc_consList_param]
QED

(* Lean: ConLeche.Model.LfpDatum.accRel_agreeOff  Model_Env_LfpAcc.lean:124 *)
Theorem CL_Model_LfpDatum_accRel_agreeOff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (sigma:num -> 'V) (sigma':num -> 'V).
       CL_Model_LfpDatum_accRel L D psi rhop sigma sigma' ==> (!(i:num). D.k <= i ==> sigma i = sigma' i))
Proof
  rw [CL_Model_LfpDatum_accRel_def] >>
  `i = (i - D.k) + D.k` by decide_tac >>
  pop_assum SUBST1_TAC >>
  simp [lfpAcc_frame_param]

QED
