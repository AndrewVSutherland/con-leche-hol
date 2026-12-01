Theory CL3_Verify_OfReducePin_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Basis_Nat CL_Kernel_Expr_2
  CLT_Kernel_CoreDefs CL3_Kernel_TrustAxioms_1 CLT_Kernel_Basis_Builder
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.ofReducePin_type  Verify_OfReducePin.lean:27 *)
Theorem CL_Verify_ofReducePin_type:
  !(n:CL_Name).
    n = CL_ofReduceNatName \/ n = CL_ofReduceBoolName ==>
    (CL_ofReducePinA n).type =
      CL_Expr_forallE (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) [])
        (CL_Expr_forallE (CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) [])
           (CL_Expr_forallE
              (CL_Expr_mkAppN (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                 [CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) [];
                  CL_Expr_app (CL_Expr_const (CL_ofReduceOp n) []) (CL_Expr_bvar 1);
                  CL_Expr_bvar 0])
              (CL_Expr_mkAppN (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                 [CL_Expr_const (CL_reduceElemName (CL_ofReduceOp n)) []; CL_Expr_bvar 2; CL_Expr_bvar 1])))
Proof
  rpt strip_tac >>
  simp [CL_ofReducePinA_def, CL_ofReduceNatA_def, CL_ofReduceBoolA_def,
        CL_ofReduceRaw_def, CL_reduceElemTy_def, CL_reduceElemName_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def,
        CL_BasisDSL_bv_def, CL_Expr_mkAppN_def] >>
  rpt (COND_CASES_TAC >> simp [])
QED

(* Lean: ConLeche.Verify.reduceElem_sort  Verify_OfReducePin.lean:45 *)
Theorem CL_Verify_reduceElem_sort:
  !(env:CL_Env) (c:CL_Name).
    CL_reduceElemOk env c ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env (CL_reduceElemName c) = SOME ci /\
       (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
       (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero))
Proof
  rpt gen_tac >> Cases_on `c = CL_reduceNatName` >>
  simp [CL_reduceElemOk_def, CL_reduceElemName_def]
  >- (Cases_on `CL_Env_findQ env CL_natName` >> simp [] >>
      Cases_on `x` >>
      simp [CL_ConstantVal_matchesPin_def, CL_ConstantInfo_toConstantVal_def,
            CL_natA_def, CL_BasisDSL_type1_def])
  >- (Cases_on `CL_Env_findQ env CL_boolName` >> simp [] >>
      Cases_on `x` >>
      simp [CL_ConstantVal_matchesPin_def, CL_ConstantInfo_toConstantVal_def,
            CL_boolCvA_def])
QED

(* Lean: ConLeche.Verify.matchesPin_invT  Verify_OfReducePin.lean:87 *)
Theorem CL_Verify_matchesPin_invT:
  !(cv:CL_ConstantVal) (pin:CL_ConstantVal).
    CL_ConstantVal_matchesPin cv pin ==> cv.name = pin.name /\ cv.levelParams = pin.levelParams
Proof
  simp [CL_ConstantVal_matchesPin_def]
QED
