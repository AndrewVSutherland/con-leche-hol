Theory CL3_Verify_ProjTele_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_ProjTele CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.projTele_constsResolve  Verify_ProjTele.lean:76 *)
Theorem CL_projTele_constsResolve:
  !(k:num) (body:CL_Expr) (env:CL_Env).
    CL_Expr_constsResolve env (CL_projTele k body) <=> CL_Expr_constsResolve env body
Proof
  Induct >> simp [CL_projTele_def, CL_Expr_constsResolve_def]
QED

(* Lean: ConLeche.projTele_instantiateLevelParams  Verify_ProjTele.lean:82 *)
Theorem CL_projTele_instantiateLevelParams:
  !(k:num) (body:CL_Expr) (ks:CL_Name list) (us:CL_Level list).
    CL_Expr_instantiateLevelParams ks us (CL_projTele k body) =
      CL_projTele k (CL_Expr_instantiateLevelParams ks us body)
Proof
  Induct >> simp [CL_projTele_def, CL_Expr_instantiateLevelParams_def,
                  CL_Level_subst_def]
QED
