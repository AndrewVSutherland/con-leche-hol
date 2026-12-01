Theory CL3_Model_NatStep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs
  CL_Verify_EnvGuards_1 CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_NatSem_1
  CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6
  CL3_Model_NatSem_7 CL3_Model_NatSem_8 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_rawNatLit  Model_NatStep.lean:36 *)
Theorem CL_Model_denote_rawNatLit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_natLitSupported env ==>
       (!(a0:CL_Expr) (n:num).
          CL_rawNatLitQ a0 = SOME n ==>
          (!(d:num). CL_Verify_denote m env phi d a0 = SOME (CL_Model_natLit L env m phi n))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> disch_tac >> gen_tac >>
  Cases_on `a0` >> fs [CL_rawNatLitQ_def]
  >~ [‘CL_Expr_const _ _’] >-
   (rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_const c us) = _` >>
    Cases_on `us` >> fs [CL_rawNatLitQ_def] >>
    Cases_on `c = CL_natZeroName` >> gvs [CL_rawNatLitQ_def] >>
    simp [CL_Model_natLit_zero] >>
    drule CL_natLitSupported_inv >> strip_tac >>
    irule CL_Model_denote_levelless_const >>
    metis_tac [CL_ConstantInfo_toConstantVal_def])
  >~ [‘CL_Expr_lit _’] >-
   (rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lit l) = _` >>
    Cases_on `l` >> gvs [CL_rawNatLitQ_def] >>
    metis_tac [CL_Model_denote_natLit_spine])
QED

(* Lean: ConLeche.Model.denote_head  Model_NatStep.lean:61 *)
Theorem CL_Model_denote_head:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:num) (c:CL_Name) (ci:CL_ConstantInfo) (fa:CL_Term_Term).
          CL_Env_findQ env c = SOME ci ==>
          (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
          CL_Verify_denote m env phi d (CL_Expr_const c []) = SOME fa ==>
          fa = m c phi))
Proof
  metis_tac [CL_Model_denote_levelless_const, SOME_11]
QED
