Theory CL3_Model_AxiomReduce_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_EnvWF CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_ExprOps
  CL_Kernel_Expr_2 CL3_Kernel_TrustAxioms_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Harvest_1 CL3_Model_Harvest_2
  CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7
  CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Verify_OfReducePin_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ofReduce_shapeS  Model_AxiomReduce.lean:40 *)
Theorem CL_Model_ofReduce_shapeS:
  !(n:CL_Name) (type':CL_Expr).
    n = CL_ofReduceNatName \/ n = CL_ofReduceBoolName ==>
    type' = (CL_ofReducePinA n).type ==>
    type' =
      CL_Expr_forallE (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) [])
        (CL_Expr_forallE (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) [])
           (CL_Expr_forallE
              (CL_Expr_app
                 (CL_Expr_app
                    (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                       (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) []))
                    (CL_Expr_app (CL_Expr_const (CL_ofReduceOp n) []) (CL_Expr_bvar 1)))
                 (CL_Expr_bvar 0))
              (CL_Expr_app
                 (CL_Expr_app
                    (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                       (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) []))
                    (CL_Expr_bvar 2))
                 (CL_Expr_bvar 1))))
Proof
  rw [] >>
  Cases_on ‘CL_ofReduceBoolName = CL_ofReduceNatName’ >>
  fs [CL_ofReducePinA_def, CL_ofReduceNatA_def, CL_ofReduceBoolA_def,
      CL_ofReduceRaw_def, CL_ofReduceOp_def, CL_reduceElemTy_def, CL_reduceElemName_def,
      CL_BasisDSL_pi_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def,
      CL_BasisDSL_bv_def] >>
  Cases_on ‘CL_reduceBoolName = CL_reduceNatName’ >> fs []
QED

(* Lean: ConLeche.Model.ofReduce_gatesS  Model_AxiomReduce.lean:67 *)
Theorem CL_Model_ofReduce_gatesS:
  !(env:CL_Env) (cv:CL_ConstantVal).
    CL_ofReduceAxOk env cv ==>
    IS_SOME (CL_Env_findQ env CL_eqName) /\
    CL_reduceElemOk env (CL_ofReduceOp cv.name) /\
    (?(cvR:CL_ConstantVal).
       CL_Env_findQ env (CL_ofReduceOp cv.name) = SOME (CL_ConstantInfo_axiomInfo cvR) /\
       CL_ConstantVal_matchesPin cvR (CL_reduceOpCvA (CL_ofReduceOp cv.name))) /\
    cv.type = (CL_ofReducePinA cv.name).type
Proof
  rw [CL_ofReduceAxOk_def, CL_ConstantVal_matchesPin_def] >>
  fs [CL_reduceStoredOk_def] >>
  Cases_on ‘CL_Env_findQ env (CL_ofReduceOp cv.name)’ >> gvs [] >>
  Cases_on ‘x’ >> gvs [CL_ConstantVal_matchesPin_def]
QED
