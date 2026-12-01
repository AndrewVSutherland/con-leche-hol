Theory CL3_Verify_Cached_GuardsC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Expr
  CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Basis_Names CL3_Kernel_CoreDefs_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GuardsC_1
  CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3 CL3_Verify_Cached_GuardsC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.leafGuard_spec'  Verify_Cached_GuardsC.lean:865 *)
Theorem CL_Cached_leafGuard_spec':
  !(fab:CL_Expr) (base:CL_Expr) (fx:CL_Expr) (bx:CL_Expr).
    fab = fx ==>
    base = bx ==>
    (CL_Expr_leafGuard fab base <=>
       EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves bx)) (CL_Expr_fvarLeaves fx))
Proof
  simp [CL_Expr_leafGuard_spec]
QED
(* Lean: ConLeche.Cached.constsResolveFP_spec  Verify_Cached_GuardsC.lean:882 *)
Theorem CL_Cached_constsResolveFP_spec:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(e:CL_Expr). CL_Cached_constsResolveFP fe e <=> CL_Expr_constsResolveF fe e)
Proof
  gen_tac >> disch_tac >> Induct_on `e` >>
  simp [CL_Cached_constsResolveFP_def, CL_Expr_constsResolveF_def] >>
  Cases >> simp [CL_Cached_constsResolveFP_def, CL_Expr_constsResolveF_def]
QED
(* Lean: ConLeche.Cached.constsResolveFC_spec  Verify_Cached_GuardsC.lean:900 *)
Theorem CL_Cached_constsResolveFC_spec:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(e:CL_Expr). CL_Cached_constsResolveFC fe e <=> CL_Expr_constsResolveF fe e)
Proof
  simp [CL_Cached_constsResolveFC_def, CL_Cached_constsResolveFP_spec]
QED
