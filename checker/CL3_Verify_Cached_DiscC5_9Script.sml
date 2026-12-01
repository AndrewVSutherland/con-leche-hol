Theory CL3_Verify_Cached_DiscC5_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CoreC CLT3_Kernel_Core
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2
  CL3_Verify_Cached_DiscC5_3 CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6
  CL3_Verify_Cached_DiscC5_7 CL3_Verify_Cached_DiscC5_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.ldrStepP *)
Definition CL_Cached_ldrStepP_PairM_def:
  (CL_Cached_ldrStepP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_DeltaStep_cont a' b') =
    CL_lazyDeltaReduction_PairM mode eager r env depth n a' b' /\
  (CL_Cached_ldrStepP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_eq =
    CL_PairM_pure (CL_LazyRes_verdict T) /\
  (CL_Cached_ldrStepP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_diff =
    CL_PairM_pure (CL_LazyRes_verdict F) /\
  (CL_Cached_ldrStepP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_unknown =
    CL_PairM_pure (CL_LazyRes_unknown a b)
End

(* Aux: added instances of ConLeche.Cached.ldrNatBP *)
Definition CL_Cached_ldrNatBP_PairM_def:
  (CL_Cached_ldrNatBP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (b2:CL_Expr)) =
    CL_PairM_bind (r.defeq depth a b2) (\(v:bool). CL_PairM_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatBP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_PairM_bind (CL_lazyDeltaStep_PairM mode r env depth a b)
      (CL_Cached_ldrStepP_PairM r env depth mode eager n a b)
End

(* Aux: added instances of ConLeche.Cached.ldrNatAP *)
Definition CL_Cached_ldrNatAP_PairM_def:
  (CL_Cached_ldrNatAP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (a2:CL_Expr)) =
    CL_PairM_bind (r.defeq depth a2 b) (\(v:bool). CL_PairM_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatAP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_PairM_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_PairM r env depth b
       else
         CL_PairM_pure NONE)
      (CL_Cached_ldrNatBP_PairM r env depth mode eager n a b)
End

(* Aux: added instances of ConLeche.Cached.ldrOffP *)
Definition CL_Cached_ldrOffP_PairM_def:
  (CL_Cached_ldrOffP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_PairM_pure (CL_LazyRes_verdict v) /\
  (CL_Cached_ldrOffP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_PairM_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_PairM r env depth a
       else
         CL_PairM_pure NONE)
      (CL_Cached_ldrNatAP_PairM r env depth mode eager n a b)
End

(* Aux: added instances of ConLeche.Cached.lazyDeltaReduction_succ *)
Theorem CL_Cached_lazyDeltaReduction_succ_FueledM:
  !(eager:bool) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (n:num) (a:CL_Expr) (b:CL_Expr).
       CL_lazyDeltaReduction_FueledM mode eager r env depth (n + 1) a b =
         CL_FueledM_bind (CL_defeqOffset_FueledM r depth a b)
           (CL_Cached_ldrOffP_FueledM r env depth mode eager n a b))
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM ADD1] >>
  ONCE_REWRITE_TAC [CONJUNCT2 CL_lazyDeltaReduction_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res0` >> BETA_TAC >>
  Cases_on `res0:bool option` >> simp [CL_Cached_ldrOffP_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res1` >> BETA_TAC >>
  Cases_on `res1:CL_Expr option` >> simp [CL_Cached_ldrNatAP_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res2` >> BETA_TAC >>
  Cases_on `res2:CL_Expr option` >> simp [CL_Cached_ldrNatBP_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res3` >> BETA_TAC >>
  Cases_on `res3:CL_DeltaStep` >> simp [CL_Cached_ldrStepP_FueledM_def]
QED

Theorem CL_Cached_lazyDeltaReduction_succ_PairM:
  !(eager:bool) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (n:num) (a:CL_Expr) (b:CL_Expr).
       CL_lazyDeltaReduction_PairM mode eager r env depth (n + 1) a b =
         CL_PairM_bind (CL_defeqOffset_PairM r depth a b)
           (CL_Cached_ldrOffP_PairM r env depth mode eager n a b))
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM ADD1] >>
  ONCE_REWRITE_TAC [CONJUNCT2 CL_lazyDeltaReduction_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res0` >> BETA_TAC >>
  Cases_on `res0:bool option` >> simp [CL_Cached_ldrOffP_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res1` >> BETA_TAC >>
  Cases_on `res1:CL_Expr option` >> simp [CL_Cached_ldrNatAP_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res2` >> BETA_TAC >>
  Cases_on `res2:CL_Expr option` >> simp [CL_Cached_ldrNatBP_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> qx_gen_tac `res3` >> BETA_TAC >>
  Cases_on `res3:CL_DeltaStep` >> simp [CL_Cached_ldrStepP_PairM_def]
QED

(* Lean: ConLeche.Cached.LazySpec  Verify_Cached_DiscC5.lean:459 *)
Definition CL_Cached_LazySpec_def:
  (CL_Cached_LazySpec : CL_CheckMode -> bool -> CL_Env -> num -> num -> num -> bool) (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (f:num)
    (d:num)
    (n:num) <=>
    !(a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
      CL_Cached_CSOK mode eager env s0 ==>
      CL_Expr_WScoped d a ==>
      CL_Expr_WScoped d b ==>
      CL_Triple_CheckCM (CL_Cached_lazyDeltaReductionI mode (CL_mkFEnv env) eager f d n a b)
        (\(s:CL_Cached_CState). s = s0)
        (\(v:CL_LazyRes) (s':CL_Cached_CState).
           CL_Cached_CSOK mode eager env s' /\
           CL_Cached_Runs
             (CL_lazyDeltaReduction_FueledM mode eager (CL_fueledFns mode eager env) env d n a b)
             v /\
           CL_Cached_LazyPairWS d v)
End

(* Lean: ConLeche.Cached.LazySpec.triple  Verify_Cached_DiscC5.lean:470 *)
Theorem CL_Cached_LazySpec_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (n:num).
    CL_Cached_LazySpec mode eager env f d n ==>
    (!(a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_lazyDeltaReductionI mode (CL_mkFEnv env) eager f d n a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_LazyRes) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_lazyDeltaReduction_FueledM mode eager (CL_fueledFns mode eager env) env d n a b)
              v /\
            CL_Cached_LazyPairWS d v))
Proof
  simp [CL_Cached_LazySpec_def]
QED
