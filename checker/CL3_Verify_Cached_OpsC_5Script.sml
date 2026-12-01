Theory CL3_Verify_Cached_OpsC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1
  CLT3_Cached_ExprNodes CLT3_Kernel_Expr CL3_Cached_ExprNodes_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_Expr_1
  CL3_Kernel_Expr_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem instList_cut[local]:
  !e ws d. CL_Expr_bvarB e <= d ==> CL_Expr_instantiateList e ws d = e
Proof
  metis_tac [CL_Expr_bvarB_le, CL_Expr_instantiateList_eq_self]
QED

(* Lean: ConLeche.Expr.instantiateListP_spec  Verify_Cached_OpsC.lean:249 *)
Theorem CL_Expr_instantiateListP_spec:
  !(vs:CL_Expr list) (k:num) (e:CL_Expr) (d:num).
    k <= LENGTH vs ==> CL_Expr_instantiateListP vs e k d = CL_Expr_instantiateList e (TAKE k vs) d
Proof
  gen_tac >> completeInduct_on `k` >>
  Induct_on `e` >> rpt gen_tac >> strip_tac >>
  simp [Once CL_Expr_instantiateListP_def] >>
  (Cases_on `k = 0` >- gvs [CL_Expr_instantiateList_nil]) >>
  simp [] >> TRY (IF_CASES_TAC >- simp [instList_cut]) >>
  simp [CL_Expr_instList_app, CL_Expr_instList_lam, CL_Expr_instList_forallE,
        CL_Expr_instList_letE, CL_Expr_instList_proj, CL_Expr_mkApp_eq,
        CL_Expr_mkLam_eq, CL_Expr_mkForallE_eq, CL_Expr_mkLetE_eq,
        CL_Expr_mkProj_eq] >>
  simp [Once CL_Expr_instantiateList_def, CL_Expr_mkBvar_eq] >>
  Cases_on `n < d` >> simp [] >>
  Cases_on `n < d + k` >> simp [] >>
  `n - d < k` by decide_tac >>
  `n - d <= k` by decide_tac >>
  simp [EL_TAKE, TAKE_TAKE_T] >>
  Cases_on `n <= d` >-
    (`n - d = 0` by decide_tac >> simp [CL_Expr_instantiateList_nil]) >>
  Cases_on `CL_Expr_bvarB (EL (n - d) vs) <= d` >> simp [instList_cut]
QED
