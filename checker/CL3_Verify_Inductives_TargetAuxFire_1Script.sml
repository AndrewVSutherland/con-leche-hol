Theory CL3_Verify_Inductives_TargetAuxFire_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CL_Verify_Subst_1 CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instSeq_bvar_below  Verify_Inductives_TargetAuxFire.lean:42 *)
Theorem CL_instSeq_bvar_below:
  !(args:CL_Expr list) (t:num) (j:num).
    j + LENGTH args <= t ==> CL_Expr_instSeq args t (CL_Expr_bvar j) = CL_Expr_bvar j
Proof
  Induct_on `args` >- simp [CL_Expr_instSeq_def] >>
  rpt gen_tac >> simp [LENGTH] >> strip_tac >>
  `j <> t /\ ~(t < j) /\ j + LENGTH args <= t - 1` by decide_tac >>
  simp [CL_Expr_instSeq_def, CL_Expr_instantiate1_def, GREATER_DEF]
QED

(* Lean: ConLeche.instSeq_lam  Verify_Inductives_TargetAuxFire.lean:50 *)
Theorem CL_instSeq_lam:
  !(args:CL_Expr list) (t:num) (d:CL_Expr) (b:CL_Expr).
    LENGTH args <= t + 1 ==>
    CL_Expr_instSeq args t (CL_Expr_lam d b) =
      CL_Expr_lam (CL_Expr_instSeq args t d) (CL_Expr_instSeq args (t + 1) b)
Proof
  Induct_on `args` >- simp [CL_Expr_instSeq_def] >>
  Cases_on `t` >> simp [ADD_CLAUSES] >> rpt strip_tac
  >- (`LENGTH args = 0` by decide_tac >>
      gvs [LENGTH_NIL, CL_Expr_instSeq_def, CL_Expr_instantiate1_def]) >>
  gvs [ADD_CLAUSES, CL_Expr_instSeq_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.instSeq_letE  Verify_Inductives_TargetAuxFire.lean:75 *)
Theorem CL_instSeq_letE:
  !(args:CL_Expr list) (t:num) (ty:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    LENGTH args <= t + 1 ==>
    CL_Expr_instSeq args t (CL_Expr_letE ty v b) =
      CL_Expr_letE (CL_Expr_instSeq args t ty) (CL_Expr_instSeq args t v) (CL_Expr_instSeq args (t + 1) b)
Proof
  Induct_on `args` >- simp [CL_Expr_instSeq_def] >>
  Cases_on `t` >> simp [ADD_CLAUSES] >> rpt strip_tac
  >- (`LENGTH args = 0` by decide_tac >>
      gvs [LENGTH_NIL, CL_Expr_instSeq_def, CL_Expr_instantiate1_def]) >>
  gvs [ADD_CLAUSES, CL_Expr_instSeq_def, CL_Expr_instantiate1_def]
QED
