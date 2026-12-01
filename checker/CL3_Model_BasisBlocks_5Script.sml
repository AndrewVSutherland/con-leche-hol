Theory CL3_Model_BasisBlocks_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CLT_Term_Syntax CLT_SetTheory_Derive_Omega CL_SetModel_Ops_2 CLT_Kernel_Name CL_SetModel_Ops_3
  CLT_SetTheory_Basic CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1 CLT_SetTheory_Core
  CLT_SetModel_Value CLT_Verify_EnvPreds CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_Univ_1
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetTheory_Basic_1 CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2
  CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natZeroRa_wellDenoted  Model_BasisBlocks.lean:731 *)
Theorem CL_Model_natZeroRa_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_natZeroRa psi))
Proof
  rpt strip_tac >>
  simp [CL_Model_natZeroRa_def, CL_Semantics_WellDenoted_lam,
        CL_Model_natMotiveTy_interp, CL_Model_natMotiveTy_wellDenoted,
        CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV,
        CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_bvar,
        CL_Semantics_WellDenoted_const, CL_Semantics_interp_def,
        CL_Semantics_cons_def, CL_SetModel_bval_def,
        CL_Model_natStepTy_interp] >>
  qx_gen_tac `M` >> strip_tac >>
  `L.Mem (CL_SetTheory_natzero L) (CL_SetTheory_omega L)` by
    simp [CL_SetTheory_natzero_mem] >>
  `L.Mem M (CL_SetModel_natMotiveSpace L (psi CL_uN))` by
    simp [CL_SetModel_natMotiveSpace_def] >>
  `CL_SetModel_piV L (CL_SetTheory_omega L) (\x. CL_SetTheory_univ L (psi CL_uN)) =
   CL_SetModel_piR L (SUC (psi CL_uN)) (CL_SetTheory_omega L)
     (\x. CL_SetTheory_univ L (psi CL_uN))` by
    (irule CL_SetModel_piV_univ_eq_pos >> simp [] >>
     metis_tac []) >>
  conj_tac >-
    (irule CL_SetModel_appliesTo_of_mem_piR >> simp [] >>
     qexistsl_tac [`CL_SetTheory_omega L`, `\x. CL_SetTheory_univ L (psi CL_uN)`, `SUC (psi CL_uN)`] >>
     fs [CL_SetTheory_IsTy_omega]) >>
  conj_tac >-
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_natMotive_apply] >>
  simp [CL_SetModel_IsTy_piV, CL_SetModel_natStepSpace_def] >>
  metis_tac [CL_Model_natStepTy_wellDenoted]
QED
