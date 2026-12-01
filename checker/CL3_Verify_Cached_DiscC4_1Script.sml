Theory CL3_Verify_Cached_DiscC4_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_StateC
  CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Verify_EnvWF CLT_Verify_Shift CL_Kernel_CoreDefs_1 CLT3_Kernel_Error CLT3_Kernel_FEnv
  CL_T3PairM CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3TeleS CLT_Kernel_PropRead CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22
  CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26
  CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30
  CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_ProjGuard_1
  CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4
  CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6 CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8
  CL3_Verify_Cached_DiscC3_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isStuckHeadC_getAppFn  Verify_Cached_DiscC4.lean:58 *)
Theorem CL_Cached_isStuckHeadC_getAppFn:
  !(h:CL_Expr). CL_Cached_isStuckHeadC h ==> CL_Expr_getAppFn h = h
Proof
  Cases_on `h` >> simp [CL_Cached_isStuckHeadC_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Cached.isStuckHeadC_getAppArgs  Verify_Cached_DiscC4.lean:62 *)
Theorem CL_Cached_isStuckHeadC_getAppArgs:
  !(h:CL_Expr). CL_Cached_isStuckHeadC h ==> CL_Expr_getAppArgs h = []
Proof
  Cases_on `h` >> simp [CL_Cached_isStuckHeadC_def, CL_Expr_getAppArgs_def]
QED

(* Lean: ConLeche.Cached.ne_lam_of_getAppFn  Verify_Cached_DiscC4.lean:66 *)
Theorem CL_Cached_ne_lam_of_getAppFn:
  !(v:CL_Expr) (h:CL_Expr).
    CL_Expr_getAppFn v = h ==>
    CL_Cached_isStuckHeadC h ==>
    (!(ty:CL_Expr) (b:CL_Expr). v <> CL_Expr_lam ty b)
Proof
  rpt strip_tac >> gvs [CL_Expr_getAppFn_def, CL_Cached_isStuckHeadC_def]
QED

(* Lean: ConLeche.Cached.iotaTarget  Verify_Cached_DiscC4.lean:73 *)
Definition CL_Cached_iotaTarget_def:
  (CL_Cached_iotaTarget : CL_Env -> CL_Expr -> num option) (env:CL_Env) (CL_Expr_const c us) =
    (case CL_Env_findQ env c of
       SOME (CL_ConstantInfo_recInfo cv mI _ _ _) =>
           (if LENGTH us = LENGTH cv.levelParams then SOME (mI + 1) else NONE)
     | _ => NONE) /\
  (CL_Cached_iotaTarget : CL_Env -> CL_Expr -> num option) (env:CL_Env) _ = NONE
End

(* Lean: ConLeche.Cached.iotaTarget_rec  Verify_Cached_DiscC4.lean:86 *)
Theorem CL_Cached_iotaTarget_rec:
  !(env:CL_Env) (h:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
    h = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    LENGTH us = LENGTH cv.levelParams ==>
    CL_Cached_iotaTarget env h = SOME (mI + 1)
Proof
  rw [CL_Cached_iotaTarget_def]
QED

(* Lean: ConLeche.Cached.iotaTarget_lvl  Verify_Cached_DiscC4.lean:96 *)
Theorem CL_Cached_iotaTarget_lvl:
  !(env:CL_Env) (h:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
    h = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    ~(LENGTH us = LENGTH cv.levelParams) ==>
    CL_Cached_iotaTarget env h = NONE
Proof
  rw [CL_Cached_iotaTarget_def]
QED

(* Lean: ConLeche.Cached.iotaTarget_notrec  Verify_Cached_DiscC4.lean:106 *)
Theorem CL_Cached_iotaTarget_notrec:
  !(env:CL_Env) (h:CL_Expr) (c:CL_Name) (us:CL_Level list).
    h = CL_Expr_const c us ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==> F) ==>
    CL_Cached_iotaTarget env h = NONE
Proof
  rpt strip_tac >> gvs [CL_Cached_iotaTarget_def] >>
  Cases_on `CL_Env_findQ env c` >> fs [] >> Cases_on `x` >> fs [] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.iotaTarget_notconst  Verify_Cached_DiscC4.lean:117 *)
Theorem CL_Cached_iotaTarget_notconst:
  !(env:CL_Env) (h:CL_Expr).
    (!(c:CL_Name) (us:CL_Level list). h = CL_Expr_const c us ==> F) ==> CL_Cached_iotaTarget env h = NONE
Proof
  Cases_on `h` >> simp [CL_Cached_iotaTarget_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.iotaTarget_pos  Verify_Cached_DiscC4.lean:123 *)
Theorem CL_Cached_iotaTarget_pos:
  !(env:CL_Env) (h:CL_Expr) (k:num). CL_Cached_iotaTarget env h = SOME k ==> 0 < k
Proof
  rpt gen_tac >> Cases_on `h` >> simp [CL_Cached_iotaTarget_def] >>
  rename1 `CL_Env_findQ env c` >> Cases_on `CL_Env_findQ env c` >> simp [] >>
  Cases_on `x` >> simp [] >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Cached.iotaRec_none_of_target  Verify_Cached_DiscC4.lean:134 *)
Theorem CL_Cached_iotaRec_none_of_target:
  !(eager:bool) (env:CL_Env) (d:num) (x:CL_Expr) (h:CL_Expr).
    CL_Expr_getAppFn x = h ==>
    CL_Cached_iotaTarget env h <> SOME (LENGTH (CL_Expr_getAppArgs x)) ==>
    CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d x =
      CL_FueledM_pure NONE
Proof
  rpt strip_tac >> Cases_on `h` >>
  fs [CL_iotaRec_FueledM_def, CL_Cached_iotaTarget_def] >>
  BasicProvers.TOP_CASE_TAC >> fs [] >> BasicProvers.TOP_CASE_TAC >> fs [] >>
  IF_CASES_TAC >> fs []
QED

(* Lean: ConLeche.Cached.whnfStuckTail  Verify_Cached_DiscC4.lean:151 *)
Definition CL_Cached_whnfStuckTail_def:
  (CL_Cached_whnfStuckTail : CL_Expr -> CL_Expr list -> num -> CL_Expr option -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (h:CL_Expr)
    (L:CL_Expr list)
    (k:num)
    (SOME (e'':CL_Expr)) =
    CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e'' (DROP k L))) /\
  (CL_Cached_whnfStuckTail : CL_Expr -> CL_Expr list -> num -> CL_Expr option -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (h:CL_Expr)
    (L:CL_Expr list)
    (k:num)
    NONE =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN h L))
End

(* Lean: ConLeche.Cached.whnfStuckTail_some  Verify_Cached_DiscC4.lean:156 *)
Theorem CL_Cached_whnfStuckTail_some:
  !(h:CL_Expr) (L:CL_Expr list) (k:num) (e'':CL_Expr).
    CL_Cached_whnfStuckTail h L k (SOME e'') =
      CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e'' (DROP k L)))
Proof
  simp [CL_Cached_whnfStuckTail_def]
QED

(* Lean: ConLeche.Cached.whnfStuckTail_none  Verify_Cached_DiscC4.lean:159 *)
Theorem CL_Cached_whnfStuckTail_none:
  !(h:CL_Expr) (L:CL_Expr list) (k:num).
    CL_Cached_whnfStuckTail h L k NONE = CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN h L))
Proof
  simp [CL_Cached_whnfStuckTail_def]
QED
