Theory CL3_Verify_Cached_DiscC5_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Cached_CoreC CLT3_Kernel_Core CLT3_Kernel_FEnv
  CLT3_Cached_StateC CLT_Kernel_ExprOps CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2
  CL3_Verify_Cached_DiscC5_3 CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6
  CL3_Verify_Cached_DiscC5_7 CL3_Verify_Cached_DiscC5_8 CL3_Verify_Cached_DiscC5_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ldrStepI  Verify_Cached_DiscC5.lean:482 *)
Definition CL_Cached_ldrStepI_def:
  (CL_Cached_ldrStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_DeltaStep_cont a' b') =
    CL_Cached_lazyDeltaReductionI mode fe eager lv depth n a' b' /\
  (CL_Cached_ldrStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_eq =
    CL_StateT_pure (CL_LazyRes_verdict T) /\
  (CL_Cached_ldrStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_diff =
    CL_StateT_pure (CL_LazyRes_verdict F) /\
  (CL_Cached_ldrStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_unknown =
    CL_StateT_pure (CL_LazyRes_unknown a b)
End

(* Lean: ConLeche.Cached.ldrNatBI  Verify_Cached_DiscC5.lean:490 *)
Definition CL_Cached_ldrNatBI_def:
  (CL_Cached_ldrNatBI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (b2:CL_Expr)) =
    CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a b2) (\(v:bool).
    CL_StateT_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatBI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_StateT_bind (CL_Cached_lazyDeltaStepI mode fe eager lv depth a b)
      (CL_Cached_ldrStepI mode fe eager lv depth n a b)
End

(* Lean: ConLeche.Cached.ldrNatAI  Verify_Cached_DiscC5.lean:498 *)
Definition CL_Cached_ldrNatAI_def:
  (CL_Cached_ldrNatAI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> bool -> CL_Expr option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (fold:bool)
    (SOME (a2:CL_Expr)) =
    CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a2 b) (\(v:bool).
    CL_StateT_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatAI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> bool -> CL_Expr option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (fold:bool)
    NONE =
    CL_StateT_bind (if fold then CL_Cached_reduceNatI mode fe eager lv depth b else CL_StateT_pure NONE)
      (CL_Cached_ldrNatBI mode fe eager lv depth n a b)
End

(* Lean: ConLeche.Cached.ldrOffI  Verify_Cached_DiscC5.lean:507 *)
Definition CL_Cached_ldrOffI_def:
  (CL_Cached_ldrOffI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_StateT_pure (CL_LazyRes_verdict v) /\
  (CL_Cached_ldrOffI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_StateT_bind (CL_StateT_pure (eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b)) (\(fold:bool).
    CL_StateT_bind (if fold then CL_Cached_reduceNatI mode fe eager lv depth a else CL_StateT_pure NONE)
      (CL_Cached_ldrNatAI mode fe eager lv depth n a b fold))
End

(* Lean: ConLeche.Cached.lazyDeltaReductionI_succ  Verify_Cached_DiscC5.lean:516 *)
Theorem CL_Cached_lazyDeltaReductionI_succ:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (depth:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_lazyDeltaReductionI mode fe eager lv depth (n + 1) a b =
         CL_StateT_bind (CL_Cached_defeqOffsetI mode fe eager lv depth a b)
           (CL_Cached_ldrOffI mode fe eager lv depth n a b))
Proof
  rpt strip_tac >>
  simp [GSYM ADD1, Once CL_Cached_lazyDeltaReductionI_def] >>
  AP_TERM_TAC >> MATCH_MP_TAC EQ_EXT >> Q.X_GEN_TAC `off:bool option` >>
  Cases_on `off` >> simp [CL_Cached_ldrOffI_def] >>
  AP_TERM_TAC >> MATCH_MP_TAC EQ_EXT >> Q.X_GEN_TAC `fold:bool` >>
  BETA_TAC >> AP_TERM_TAC >> MATCH_MP_TAC EQ_EXT >>
  Q.X_GEN_TAC `ar:CL_Expr option` >> Cases_on `ar` >>
  simp [CL_Cached_ldrNatAI_def] >>
  AP_TERM_TAC >> MATCH_MP_TAC EQ_EXT >> Q.X_GEN_TAC `br:CL_Expr option` >>
  Cases_on `br` >> simp [CL_Cached_ldrNatBI_def] >>
  AP_TERM_TAC >> MATCH_MP_TAC EQ_EXT >> Q.X_GEN_TAC `step:CL_DeltaStep` >>
  Cases_on `step` >> simp [CL_Cached_ldrStepI_def]
QED
