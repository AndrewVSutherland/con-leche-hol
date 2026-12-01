Theory CL3_Verify_Cached_DiscC5_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Env CLT_Kernel_ExprOps
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2
  CL3_Verify_Cached_DiscC5_3 CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6
  CL3_Verify_Cached_DiscC5_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ldrStepP  Verify_Cached_DiscC5.lean:421 *)
Definition CL_Cached_ldrStepP_CheckM_def:
  (CL_Cached_ldrStepP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_DeltaStep_cont a' b') =
    CL_lazyDeltaReduction_CheckM mode eager r env depth n a' b' /\
  (CL_Cached_ldrStepP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_eq =
    CL_Except_ok (CL_LazyRes_verdict T) /\
  (CL_Cached_ldrStepP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_diff =
    CL_Except_ok (CL_LazyRes_verdict F) /\
  (CL_Cached_ldrStepP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_unknown =
    CL_Except_ok (CL_LazyRes_unknown a b)
End

Definition CL_Cached_ldrStepP_FueledM_def:
  (CL_Cached_ldrStepP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_DeltaStep_cont a' b') =
    CL_lazyDeltaReduction_FueledM mode eager r env depth n a' b' /\
  (CL_Cached_ldrStepP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_eq =
    CL_FueledM_pure (CL_LazyRes_verdict T) /\
  (CL_Cached_ldrStepP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_diff =
    CL_FueledM_pure (CL_LazyRes_verdict F) /\
  (CL_Cached_ldrStepP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    CL_DeltaStep_unknown =
    CL_FueledM_pure (CL_LazyRes_unknown a b)
End

(* Lean: ConLeche.Cached.ldrNatBP  Verify_Cached_DiscC5.lean:429 *)
Definition CL_Cached_ldrNatBP_CheckM_def:
  (CL_Cached_ldrNatBP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (b2:CL_Expr)) =
    CL_Except_bind (r.defeq depth a b2) (\(v:bool). CL_Except_ok (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatBP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Except_bind (CL_lazyDeltaStep_CheckM mode r env depth a b)
      (CL_Cached_ldrStepP_CheckM r env depth mode eager n a b)
End

Definition CL_Cached_ldrNatBP_FueledM_def:
  (CL_Cached_ldrNatBP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (b2:CL_Expr)) =
    CL_FueledM_bind (r.defeq depth a b2) (\(v:bool). CL_FueledM_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatBP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_FueledM_bind (CL_lazyDeltaStep_FueledM mode r env depth a b)
      (CL_Cached_ldrStepP_FueledM r env depth mode eager n a b)
End

(* Lean: ConLeche.Cached.ldrNatAP  Verify_Cached_DiscC5.lean:435 *)
Definition CL_Cached_ldrNatAP_CheckM_def:
  (CL_Cached_ldrNatAP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (a2:CL_Expr)) =
    CL_Except_bind (r.defeq depth a2 b) (\(v:bool). CL_Except_ok (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatAP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Except_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_CheckM r env depth b
       else
         CL_Except_ok NONE)
      (CL_Cached_ldrNatBP_CheckM r env depth mode eager n a b)
End

Definition CL_Cached_ldrNatAP_FueledM_def:
  (CL_Cached_ldrNatAP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (a2:CL_Expr)) =
    CL_FueledM_bind (r.defeq depth a2 b) (\(v:bool). CL_FueledM_pure (CL_LazyRes_verdict v)) /\
  (CL_Cached_ldrNatAP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> CL_Expr option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_FueledM_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_FueledM r env depth b
       else
         CL_FueledM_pure NONE)
      (CL_Cached_ldrNatBP_FueledM r env depth mode eager n a b)
End

(* Lean: ConLeche.Cached.ldrOffP  Verify_Cached_DiscC5.lean:443 *)
Definition CL_Cached_ldrOffP_CheckM_def:
  (CL_Cached_ldrOffP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_Except_ok (CL_LazyRes_verdict v) /\
  (CL_Cached_ldrOffP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Except_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_CheckM r env depth a
       else
         CL_Except_ok NONE)
      (CL_Cached_ldrNatAP_CheckM r env depth mode eager n a b)
End

Definition CL_Cached_ldrOffP_FueledM_def:
  (CL_Cached_ldrOffP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_FueledM_pure (CL_LazyRes_verdict v) /\
  (CL_Cached_ldrOffP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> num -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (n:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_FueledM_bind
      (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
         CL_reduceNat_FueledM r env depth a
       else
         CL_FueledM_pure NONE)
      (CL_Cached_ldrNatAP_FueledM r env depth mode eager n a b)
End

(* Lean: ConLeche.Cached.lazyDeltaReduction_succ  Verify_Cached_DiscC5.lean:451 *)
Theorem CL_Cached_lazyDeltaReduction_succ_CheckM:
  !(eager:bool) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (mode:CL_CheckMode) (n:num) (a:CL_Expr) (b:CL_Expr).
    CL_lazyDeltaReduction_CheckM mode eager r env depth (n + 1) a b =
      CL_Except_bind (CL_defeqOffset_CheckM r depth a b)
        (CL_Cached_ldrOffP_CheckM r env depth mode eager n a b)
Proof
  rpt gen_tac >>
  simp [GSYM ADD1, Once CL_lazyDeltaReduction_CheckM_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  rename1 ‘CL_Cached_ldrOffP_CheckM _ _ _ _ _ _ _ _ off’ >>
  Cases_on ‘off’ >> simp [CL_Cached_ldrOffP_CheckM_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  rename1 ‘CL_Cached_ldrNatAP_CheckM _ _ _ _ _ _ _ _ na’ >>
  Cases_on ‘na’ >> simp [CL_Cached_ldrNatAP_CheckM_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  rename1 ‘CL_Cached_ldrNatBP_CheckM _ _ _ _ _ _ _ _ nb’ >>
  Cases_on ‘nb’ >> simp [CL_Cached_ldrNatBP_CheckM_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  rename1 ‘CL_Cached_ldrStepP_CheckM _ _ _ _ _ _ _ _ step’ >>
  Cases_on ‘step’ >> simp [CL_Cached_ldrStepP_CheckM_def]
QED
