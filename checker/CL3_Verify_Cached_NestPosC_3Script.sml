Theory CL3_Verify_Cached_NestPosC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase
  CLT_Verify_EnvWF CLT_Verify_Shift CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_NestPosC_1
  CL3_Verify_Cached_NestPosC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Runs.reducedFormer_hasFvar  Verify_Cached_NestPosC.lean:114 *)
Theorem CL_Cached_Runs_reducedFormer_hasFvar:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (cvR:CL_ConstantVal) (n:num).
       ~CL_Expr_hasFvar cv.type ==>
       CL_Cached_Runs (CL_reducedFormer_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv n) cvR ==>
       ~CL_Expr_hasFvar cvR.type)
Proof
  rw [CL_Cached_Runs_def, CL_reducedFormer_datF] >>
  qspecl_then [`CL_fueledOps CL_CheckMode_verified FF`, `env`,
                `cv`, `cvR`, `n`] mp_tac CL_reducedFormer_hasFvar >>
  simp [] >>
  simp [CL_fueledOps_def] >>
  metis_tac [CL_whnf_WScoped]
QED
