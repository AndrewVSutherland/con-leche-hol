Theory CL3_Verify_Subst_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL_Verify_Shift_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.liftLooseBVars_eq_self  Verify_Subst.lean:156 *)
Theorem CL_Expr_liftLooseBVars_eq_self:
  !(k:num) (e:CL_Expr) (c:num). CL_Expr_looseBVarsBounded c e ==> CL_Expr_liftLooseBVars k c e = e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_looseBVarsBounded_def, CL_Expr_liftLooseBVars_def,
        arithmeticTheory.NOT_LESS_EQUAL]
QED

(* Lean: ConLeche.Expr.liftLooseBVars_instantiate1  Verify_Subst.lean:171 *)
Theorem CL_Expr_liftLooseBVars_instantiate1:
  !(v:CL_Expr).
    CL_Expr_looseBVarsBounded 0 v ==>
    (!(e:CL_Expr) (k:num) (c:num) (j:num).
       j >= c ==>
       CL_Expr_instantiate1 (CL_Expr_liftLooseBVars k c e) v (j + k) =
         CL_Expr_liftLooseBVars k c (CL_Expr_instantiate1 e v j))
Proof
  gen_tac >> strip_tac >>
  `!k c. CL_Expr_liftLooseBVars k c v = v` by
    metis_tac [CL_Expr_liftLooseBVars_eq_self,
               CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ] >>
  Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_liftLooseBVars_def,
        GREATER_EQ, GREATER_DEF] >>
  rpt strip_tac >>
  TRY (first_x_assum (qspecl_then [`k`, `c + 1`, `j + 1`] mp_tac) >>
       simp [GSYM ADD1, ADD_CLAUSES]) >>
  rpt (COND_CASES_TAC >> fs [CL_Expr_instantiate1_def,
                            CL_Expr_liftLooseBVars_def, GREATER_EQ, GREATER_DEF]) >>
  gvs [] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Expr.mkAppN_instantiate1  Verify_Subst.lean:284 *)
Theorem CL_Expr_mkAppN_instantiate1:
  !(v:CL_Expr) (args:CL_Expr list) (h:CL_Expr) (k:num).
    CL_Expr_instantiate1 (CL_Expr_mkAppN h args) v k =
      CL_Expr_mkAppN (CL_Expr_instantiate1 h v k) (MAP (\(x:CL_Expr). CL_Expr_instantiate1 x v k) args)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.ErasedEq.symm  Verify_Subst.lean:298 *)
Theorem CL_Expr_ErasedEq_symm:
  !(e1:CL_Expr) (e2:CL_Expr). CL_Expr_ErasedEq e1 e2 ==> CL_Expr_ErasedEq e2 e1
Proof
  Induct >> gen_tac >> Cases_on `e2` >>
  simp [CL_Expr_ErasedEq_def] >> metis_tac []
QED
