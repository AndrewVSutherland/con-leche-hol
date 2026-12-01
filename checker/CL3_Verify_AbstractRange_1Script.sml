Theory CL3_Verify_AbstractRange_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.abstractRange_zero  Verify_AbstractRange.lean:22 *)
Theorem CL_abstractRange_zero:
  !(e:CL_Expr) (d:num) (c:num). CL_Expr_abstractRange e d 0 c = e
Proof
  Induct >> simp [CL_Expr_abstractRange_def, GSYM NOT_LESS]
QED

(* Lean: ConLeche.abstractRange_succ  Verify_AbstractRange.lean:29 *)
Theorem CL_abstractRange_succ:
  !(e:CL_Expr) (d:num) (k:num) (c:num).
    CL_Expr_abstractRange e d (k + 1) c = CL_Expr_abstractRange (CL_Expr_abstract1 e (d + k) c) d k (c + 1)
Proof
  Induct >> simp [CL_Expr_abstractRange_def, CL_Expr_abstract1_def] >>
  rpt gen_tac >>
  rename1 `CL_Expr_fvar idx ty` >>
  Cases_on `idx = d + k` >> gvs [CL_Expr_abstractRange_def] >>
  `(d <= idx /\ idx < d + (k + 1)) <=> (d <= idx /\ idx < d + k)`
    by intLib.ARITH_TAC >> simp []
QED

(* Lean: ConLeche.abstractRange_eq_self  Verify_AbstractRange.lean:57 *)
Theorem CL_abstractRange_eq_self:
  !(e:CL_Expr) (d:num) (k:num) (c:num). CL_Expr_fvarsBelow d e ==> CL_Expr_abstractRange e d k c = e
Proof
  Induct >> rw [CL_Expr_fvarsBelow_def, CL_Expr_abstractRange_def] >>
  fs [GSYM NOT_LESS]
QED
