Theory CL3_Model_NatEqs_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CL_Verify_EnvGuards_1 CLT_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_CoreDefs CLT_Verify_Denote CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natSelfHead_cmp_ne_pred[local]:
  c = CL_natBeqName \/ c = CL_natBleName ==> c <> CL_natPredName
Proof
  strip_tac >> gvs [] >> EVAL_TAC
QED

Theorem natSelfHead_bool_ne_op[local]:
  MEM c CL_natOpNames ==> c <> CL_boolName
Proof
  strip_tac >>
  `EVERY (\x. CL_boolName <> x) CL_natOpNames` by EVAL_TAC >>
  metis_tac [CL_Verify_ne_of_mem_natOpNames]
QED

Theorem natSelfHead_binShape[local]:
  MEM c CL_natOpNames /\ c <> CL_natPredName /\
  CL_natOpTyPinned
    <| consts := CL_ConstantInfo_defnInfo
         (<| name := c; levelParams := lps; type := ty |> : CL_ConstantVal)
         v hint :: env.consts; tables := env.tables |> c ty ==>
  ty = CL_Expr_forallE (CL_Expr_const CL_natName [])
         (CL_Expr_forallE (CL_Expr_const CL_natName [])
            (CL_Expr_const (CL_Model_natOpCodN c) [])) /\
  ((c = CL_natBeqName \/ c = CL_natBleName) ==>
    ?ci. CL_Env_findQ env CL_boolName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = [])
Proof
  strip_tac >>
  drule_all_then strip_assume_tac CL_Model_natOpTyPinned_shape_bin >>
  drule_then assume_tac natSelfHead_bool_ne_op >>
  `!e:CL_Env. <|consts := e.consts; tables := e.tables|> = e`
    by simp [CL_Env_component_equality] >>
  Cases_on `c = CL_natBeqName \/ c = CL_natBleName` >>
  gvs [CL_Model_natOpCodN_def, CL_Env_findQ_cons, CL_ConstantInfo_name_def,
       CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.natSelfHead_install  Model_NatEqs.lean:942 *)
Theorem CL_Model_natSelfHead_install:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num) (c:CL_Name).
          MEM c CL_natOpNames ==>
          (!(lps:CL_Name list) (type':CL_Expr) (value':CL_Expr) (hint:CL_ReducibilityHint).
             CL_Env_findQ env c = NONE ==>
             CL_natOpTyPinned
               <| consts := (CL_ConstantInfo_defnInfo
                             (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                             value'
                             hint ::
                             env.consts) ;
                  tables := env.tables |>
               c
               type' ==>
             CL_natLitSupported env ==>
             (!(Ta:(CL_Name -> num) -> CL_Term_Term).
                (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 type' = SOME (Ta psi)) ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (Ta psi)) ==>
                (!(A:(CL_Name -> num) -> CL_Term_Term).
                   (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 2 value' = SOME (A psi)) ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V).
                      L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho (Ta psi))) ==>
                   (c <> CL_natPredName ==>
                    CL_Model_NatBinHead L env (FST mp) phi value'
                      (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp (CL_Model_natOpCodN c) phi))) /\
                   (c = CL_natPredName ==>
                    CL_Model_NatUnHead L env (FST mp) phi value'
                      (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp CL_natName phi))) /\
                   (c = CL_natBeqName \/ c = CL_natBleName ==>
                    (?(ciB:CL_ConstantInfo).
                       CL_Env_findQ env CL_boolName = SOME ciB /\
                       (CL_ConstantInfo_toConstantVal ciB).levelParams = [])))))))
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac CL_natLitSupported_inv >>
  `(CL_ConstantInfo_toConstantVal (CL_ConstantInfo_indInfo cv caps)).levelParams = []`
    by simp [CL_ConstantInfo_toConstantVal_def] >|
  [
    drule_all_then strip_assume_tac natSelfHead_binShape >>
    `?ci. CL_Env_findQ env (CL_Model_natOpCodN c) = SOME ci /\
          (CL_ConstantInfo_toConstantVal ci).levelParams = []`
      by (Cases_on `c = CL_natBeqName \/ c = CL_natBleName` >>
          fs [CL_Model_natOpCodN_def] >> metis_tac []) >>
    `Ta phi = CL_Term_Term_pi (FST mp CL_natName phi)
       (CL_Term_Term_pi (FST mp CL_natName phi) (FST mp (CL_Model_natOpCodN c) phi))`
      by (drule_all CL_Model_denote_pinnedBinTy >>
          disch_then (qspecl_then [`phi`] assume_tac) >>
          metis_tac [optionTheory.SOME_11]) >>
    irule CL_Model_natBinHead_of_parts >>
    simp [] >> TRY (qexists_tac `A phi`) >> fs [] >> metis_tac [],
    drule_all_then assume_tac CL_Model_natOpTyPinned_shape_un >>
    `Ta phi = CL_Term_Term_pi (FST mp CL_natName phi) (FST mp CL_natName phi)`
      by (drule_all CL_Model_denote_pinnedUnTy >>
          disch_then (qspecl_then [`phi`] assume_tac) >>
          metis_tac [optionTheory.SOME_11]) >>
    irule CL_Model_natUnHead_of_parts >>
    simp [] >> TRY (qexists_tac `A phi`) >> fs [] >> metis_tac [],
    metis_tac [natSelfHead_cmp_ne_pred, natSelfHead_binShape],
    metis_tac [natSelfHead_cmp_ne_pred, natSelfHead_binShape]
  ]
QED
