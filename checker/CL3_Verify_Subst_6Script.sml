Theory CL3_Verify_Subst_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4
  CL3_Verify_Subst_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instSeq_forallE  Verify_Subst.lean:1040 *)
Theorem CL_Expr_instSeq_forallE:
  !(args:CL_Expr list) (t:num) (d:CL_Expr) (b:CL_Expr).
    LENGTH args <= t + 1 ==>
    CL_Expr_instSeq args t (CL_Expr_forallE d b) =
      CL_Expr_forallE (CL_Expr_instSeq args t d) (CL_Expr_instSeq args (t + 1) b)
Proof
  Induct_on `args` >- simp [CL_Expr_instSeq_def] >>
  rpt gen_tac >> simp [CL_Expr_instSeq_def, CL_Expr_instantiate1_def] >>
  strip_tac >> Cases_on `t = 0`
  >- (`LENGTH args = 0` by intLib.ARITH_TAC >>
      `args = []` by fs [] >> gvs [CL_Expr_instSeq_def]) >>
  `t - 1 + 1 = t` by intLib.ARITH_TAC >> simp []
QED

(* Lean: ConLeche.Expr.instSeq_app  Verify_Subst.lean:1068 *)
Theorem CL_Expr_instSeq_app:
  !(args:CL_Expr list) (t:num) (f:CL_Expr) (a:CL_Expr).
    CL_Expr_instSeq args t (CL_Expr_app f a) =
      CL_Expr_app (CL_Expr_instSeq args t f) (CL_Expr_instSeq args t a)
Proof
  Induct_on `args` >> simp [CL_Expr_instSeq_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.instantiate1_sort  Verify_Subst.lean:1173 *)
Theorem CL_Expr_instantiate1_sort:
  !(u:CL_Level) (v:CL_Expr) (d:num). CL_Expr_instantiate1 (CL_Expr_sort u) v d = CL_Expr_sort u
Proof
  simp [CL_Expr_instantiate1_def]
QED
