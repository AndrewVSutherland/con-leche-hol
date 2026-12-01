Theory CL3_Model_NatStep_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CL_Verify_EnvGuards_1 CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_Model_Rules_Inputs CLT_Model_Env_EnvModel CLT3_Kernel_CoreDefs CL_Semantics_Interp_1 CL_Kernel_Name_1
  CLT_Verify_Level CLT_Rules_Rel CLT_Verify_Denote CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Verify_EnvGuards_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CoreDefs_1
  CL3_Model_NatStep_1 CL3_Model_NatStep_2 CL3_Model_NatStep_3 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natBinOp_input_names:
  !c. MEM c CL_Rules_natBinOpNames ==>
      (MEM c CL_natOpNames \/ MEM c CL_natDivModNames) /\ c <> CL_natPredName
Proof
  simp [CL_Rules_natBinOpNames_def, CL_natOpNames_def, CL_natDivModNames_def] >>
  rw [] >>
  simp [CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
        CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
        CL_natBleName_def, CL_natDivName_def, CL_natModName_def,
        CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
        CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def,
        CL_Str_11]
QED

Theorem natBinOp_nat_const:
  !env. CL_natLitSupported env ==>
    ?ci. CL_Env_findQ env CL_natName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = []
Proof
  rpt strip_tac >> drule CL_natLitSupported_inv >> strip_tac >>
  qexists_tac `CL_ConstantInfo_indInfo cv caps` >>
  simp [CL_ConstantInfo_toConstantVal_def]
QED

Theorem natBinOp_mem_type:
  !L env m ds c ci phi ta rho.
    CL_Model_EnvModelM L env m ds /\ CL_Env_findQ env c = SOME ci /\
    CL_Verify_denote m env phi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta ==>
    L.Mem (CL_Semantics_interp L rho (m c phi)) (CL_Semantics_interp L rho ta)
Proof
  rw [CL_Model_EnvModelM_def] >>
  metis_tac [CL_Env_findQ_name, CL_Env_findQ_mem]
QED

Theorem natBinOp_interp_type:
  !L env m phi rho cod.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Semantics_interp L rho
      (CL_Term_Term_pi (m CL_natName phi)
        (CL_Term_Term_pi (m CL_natName phi) (m cod phi))) =
    CL_SetModel_piV L (CL_Semantics_interp L rho (m CL_natName phi))
      (\x. CL_SetModel_piV L (CL_Semantics_interp L rho (m CL_natName phi))
        (\y. CL_Semantics_interp L rho (m cod phi)))
Proof
  rpt strip_tac >> simp [CL_Semantics_interp_pi] >> AP_TERM_TAC >>
  rw [FUN_EQ_THM] >>
  `CL_Semantics_interp L (CL_Semantics_cons x rho) (m CL_natName phi) =
   CL_Semantics_interp L rho (m CL_natName phi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  asm_rewrite_tac [] >> AP_TERM_TAC >> rw [FUN_EQ_THM] >>
  metis_tac [CL_Model_acval_interp_closed]
QED

(* Lean: ConLeche.Model.natOpHead_of  Model_NatStep.lean:243 *)
Theorem CL_Model_natOpHead_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num). CL_Model_Rules_NatOpHead L env (FST mp) phi))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  PairCases_on `mp` >> fs [CL_Model_Rules_NatOpHead_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule natBinOp_input_names >> strip_tac >>
  `CL_Model_NatOpGuardLaw env` by
    (mp_tac (Q.SPEC `L` CL_Model_natOpGuardLaw_of) >>
     simp [] >> disch_then (qspecl_then [`env`,`(mp0,mp1)`] mp_tac) >> simp []) >>
  `CL_natOpGuard env c /\ EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c)` by
    metis_tac [CL_Model_NatOpGuardLaw_def] >>
  `CL_natLitSupported env` by metis_tac [CL_natOpGuard_inv] >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  qpat_x_assum `IS_SOME _` mp_tac >> Cases_on `CL_Env_findQ env c` >> simp [] >>
  `CL_natOpTyPinned env c (CL_ConstantInfo_toConstantVal x).type` by
    metis_tac [CL_natOpTyPinned_of_deps] >>
  `(CL_ConstantInfo_toConstantVal x).levelParams = []` by
    metis_tac [CL_natOpDepsOk_inv, CL_mem_natOpDeps_self, optionTheory.SOME_11] >>
  `ca = mp0 c phi` by metis_tac [CL_Model_denote_head] >>
  drule natBinOp_nat_const >> strip_tac >>
  drule_all CL_Model_natOpTyPinned_shape_bin >> strip_tac >>
  `?codN codCi. cod = CL_Expr_const codN [] /\
               CL_Env_findQ env codN = SOME codCi /\
               (CL_ConstantInfo_toConstantVal codCi).levelParams = []` by
    (Cases_on `c = CL_natBeqName \/ c = CL_natBleName` >> metis_tac []) >>
  `CL_Verify_denote mp0 env phi 0 (CL_ConstantInfo_toConstantVal x).type =
   SOME (CL_Term_Term_pi (mp0 CL_natName phi)
          (CL_Term_Term_pi (mp0 CL_natName phi) (mp0 codN phi)))` by
    (asm_rewrite_tac [] >> metis_tac [CL_Model_denote_pinnedBinTy]) >>
  drule_all natBinOp_mem_type >> disch_then (qspec_then `rho` mp_tac) >>
  simp [CL_Model_substFn_nil] >>
  drule_all natBinOp_interp_type >>
  disch_then (qspecl_then [`phi`,`rho`,`codN`] (fn th => simp [th])) >>
  simp [CL_SetModel_piV_def] >> metis_tac []
QED
