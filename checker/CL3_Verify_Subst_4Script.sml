Theory CL3_Verify_Subst_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL_Verify_Shift_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiate1Lift_instantiate1  Verify_Subst.lean:607 *)
Theorem CL_Expr_instantiate1Lift_instantiate1:
  !(a:CL_Expr) (s:CL_Expr).
    CL_Expr_looseBVarsBounded 0 s ==>
    (!(e:CL_Expr) (k:num) (u:num).
       CL_Expr_instantiate1 (CL_Expr_instantiate1Lift e a k) s (k + u) =
         CL_Expr_instantiate1Lift (CL_Expr_instantiate1 e s (k + 1 + u)) (CL_Expr_instantiate1 a s u) k)
Proof
  rpt gen_tac >> strip_tac >>
  ‘!v k. CL_Expr_instantiate1Lift s v k = s’ by
    metis_tac [CL_Expr_instantiate1Lift_eq_self,
               CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ] >>
  ‘!k u. CL_Expr_instantiate1 (CL_Expr_liftLooseBVars k 0 a) s (k + u) =
         CL_Expr_liftLooseBVars k 0 (CL_Expr_instantiate1 a s u)’ by
    (rpt gen_tac >> ONCE_REWRITE_TAC [ADD_COMM] >>
     irule CL_Expr_liftLooseBVars_instantiate1 >> simp [GREATER_EQ]) >>
  Induct >> fs [GSYM ADD1, ADD_CLAUSES] >>
  simp [CL_Expr_instantiate1_def, CL_Expr_instantiate1Lift_def,
        GSYM ADD1, ADD_CLAUSES] >>
  rpt gen_tac >>
  rpt (IF_CASES_TAC >> fs [CL_Expr_instantiate1_def, CL_Expr_instantiate1Lift_def,
                           GSYM ADD1, ADD_CLAUSES] >> TRY intLib.ARITH_TAC) >>
  rpt (qpat_x_assum
    ‘!k u. CL_Expr_instantiate1 (CL_Expr_instantiate1Lift _ _ _) _ _ = _’
    (qspecl_then [‘SUC k’, ‘u’] assume_tac)) >>
  fs [GSYM ADD1, ADD_CLAUSES]
QED
