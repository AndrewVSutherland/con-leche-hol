Theory CL3_Model_BasisBlocks_6
Ancestors
  CLT_Prelude CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CLT_Term_Syntax CLT_SetTheory_Derive_Omega CL_SetModel_Ops_2 CLT_Kernel_Name CL_SetModel_Ops_3
  CLT_SetTheory_Basic CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CLT_Term_Const CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1
  CLT_SetTheory_Core CLT_SetTheory_Derive_Natrec CLT_SetModel_Value CLT_Verify_EnvPreds
  CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Basic_1
  CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4
  CL3_Model_BasisBlocks_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natSuccRa_wellDenoted  Model_BasisBlocks.lean:758 *)
Theorem CL_Model_natSuccRa_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_natSuccRa psi))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  let
    val wd = CONJUNCTS CL_Semantics_WellDenoted_def
    val lam = List.nth (wd,1)
    val app = List.nth (wd,2)
    val atoms = List.drop (wd,7)
    val interp = [CL_Semantics_interp_def, CL_Semantics_cons_def,
                  CL_SetModel_bval_def, CL_Term_lv_def,
                  CL_List_getD_def, CL_Option_getD_def, oEL_def]
  in
    `!M n. L.Mem M (CL_SetModel_natMotiveSpace L (psi CL_uN)) /\
           L.Mem n (CL_SetTheory_omega L) ==>
           CL_SetTheory_IsTy L (CL_SetTheory_app L M n)` by
      (metis_tac [CL_SetModel_natMotive_apply, CL_SetTheory_IsTy_of_mem_univ]) >>
    simp (atoms @ [CL_Model_natSuccRa_def, lam, CL_Model_natMotiveTy_interp,
          CL_Model_natMotiveTy_wellDenoted, CL_Model_natStepTy_interp,
          CL_Semantics_interp_def, CL_Semantics_cons_def, CL_SetModel_bval_def,
          CL_SetTheory_IsTy_omega]) >>
    conj_tac
    >- simp [CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV] >>
    gen_tac >> disch_tac >> rpt conj_tac
    >- (simp (app :: atoms @ interp) >>
        `CL_SetModel_natMotiveSpace L (psi CL_uN) =
         CL_SetModel_piR L (SUC (psi CL_uN)) (CL_SetTheory_omega L)
                          (\k. CL_SetTheory_univ L (psi CL_uN))` by
          (simp [CL_SetModel_natMotiveSpace_def] >>
           irule CL_SetModel_piV_univ_eq_pos >> simp [] >>
           metis_tac [CL_SetTheory_natzero_mem]) >>
        fs [] >>
        metis_tac [CL_SetModel_appliesTo_of_mem_piR, CL_SetTheory_IsTy_omega,
                   CL_SetTheory_natzero_mem])
    >- metis_tac [CL_SetTheory_natzero_mem] >>
    gen_tac >> disch_tac >> rpt conj_tac
    >- metis_tac [CL_Model_natStepTy_wellDenoted]
    >- simp [CL_SetModel_natStepSpace_def, CL_SetModel_IsTy_piV] >>
    rpt strip_tac >>
    CONV_TAC (REWR_CONV app) >> rpt conj_tac
    >- (SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) (app :: atoms @ interp) >>
        fs [CL_SetModel_natStepSpace_def] >>
        metis_tac [CL_SetModel_appliesTo_of_mem_piV, CL_SetTheory_IsTy_omega])
    >- (irule CL_Model_natRecSpine_wellDenoted >>
        ASM_SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) (atoms @ interp)) >>
    ASM_SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) interp >>
    rename1 `CL_SetModel_AppliesTo L (CL_SetTheory_app L s n) _` >>
    rename1 `L.Mem s (CL_SetModel_natStepSpace L M)` >>
    rename1 `L.Mem z (CL_SetTheory_app L M (CL_SetTheory_natzero L))` >>
    `L.Mem (CL_SetTheory_app L s n)
       (CL_SetModel_piV L (CL_SetTheory_app L M n)
           (\k. CL_SetTheory_app L M (CL_SetTheory_natsucc L n)))` by
      (mp_tac (ISPECL [``L:'V CL_SetTheory_ops``,
         ``CL_SetTheory_omega (L:'V CL_SetTheory_ops)``, ``s:'V``, ``n:'V``,
         ``\k. CL_SetModel_piV (L:'V CL_SetTheory_ops) (CL_SetTheory_app L M k)
                  (\y. CL_SetTheory_app L M (CL_SetTheory_natsucc L k))``]
         CL_SetModel_app_mem_piV) >>
       fs [CL_SetModel_natStepSpace_def]) >>
    `CL_SetTheory_app L
       (CL_SetTheory_app L (CL_SetTheory_app L
         (CL_SetTheory_app L (CL_SetModel_natRecV L (psi CL_uN)) M) z) s) n =
       CL_SetTheory_natrec L z s n` by metis_tac [CL_SetModel_natRecV_app] >>
    asm_rewrite_tac [] >>
    irule (ISPECL [``L:'V CL_SetTheory_ops``,
         ``CL_SetTheory_app (L:'V CL_SetTheory_ops) M n``,
         ``CL_SetTheory_app (L:'V CL_SetTheory_ops) s n``,
         ``CL_SetTheory_natrec (L:'V CL_SetTheory_ops) z s n``,
         ``\y:'V. CL_SetTheory_app (L:'V CL_SetTheory_ops) M (CL_SetTheory_natsucc L n)``]
      CL_SetModel_appliesTo_of_mem_piV) >>
    simp [] >> metis_tac [CL_SetModel_natRecV_mem_fibre]
  end
QED
