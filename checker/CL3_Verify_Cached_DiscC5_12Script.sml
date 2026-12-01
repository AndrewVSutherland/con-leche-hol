Theory CL3_Verify_Cached_DiscC5_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Name
  CLT3_Cached_CoreC CLT3_Kernel_FEnv CLT3_Cached_StateC CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Kernel_CoreDefs_1 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3
  CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6 CL3_Verify_Cached_DiscC5_7
  CL3_Verify_Cached_DiscC5_8 CL3_Verify_Cached_DiscC5_9 CL3_Verify_Cached_DiscC5_10 CL3_Verify_Cached_DiscC5_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.bodyTailP  Verify_Cached_DiscC5.lean:663 *)
Definition CL_Cached_bodyTailP_CheckM_def:
  (CL_Cached_bodyTailP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (a1:CL_Expr)
    (b1:CL_Expr) =
    CL_Except_bind (CL_defeqProjPair_CheckM mode r env depth a1 b1) (\(r1:bool).
    if r1 then
      CL_Except_ok T
    else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
      CL_defeqStuck_CheckM mode r env depth a1 b1
    else
      CL_Except_bind (r.whnfCore F depth a1) (\(a2:CL_Expr).
      CL_Except_bind (r.whnfCore F depth b1) (\(b2:CL_Expr).
      if a2 = a1 /\ b2 = b1 then CL_defeqStuck_CheckM mode r env depth a1 b1 else r.defeq depth a2 b2)))
End

Definition CL_Cached_bodyTailP_FueledM_def:
  (CL_Cached_bodyTailP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (a1:CL_Expr)
    (b1:CL_Expr) =
    CL_FueledM_bind (CL_defeqProjPair_FueledM mode r env depth a1 b1)
      (\(r1:bool).
         if r1 then
           CL_FueledM_pure T
         else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
           CL_defeqStuck_FueledM mode r env depth a1 b1
         else
           CL_FueledM_bind (r.whnfCore F depth a1)
             (\(a2:CL_Expr).
                CL_FueledM_bind (r.whnfCore F depth b1)
                  (\(b2:CL_Expr).
                     if a2 = a1 /\ b2 = b1 then
                       CL_defeqStuck_FueledM mode r env depth a1 b1
                     else
                       r.defeq depth a2 b2)))
End

(* Lean: ConLeche.Cached.bodyLazyP  Verify_Cached_DiscC5.lean:673 *)
Definition CL_Cached_bodyLazyP_CheckM_def:
  (CL_Cached_bodyLazyP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_verdict v) =
    CL_Except_ok v /\
  (CL_Cached_bodyLazyP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_unknown a1 b1) =
    CL_Cached_bodyTailP_CheckM r env depth mode a1 b1
End

Definition CL_Cached_bodyLazyP_FueledM_def:
  (CL_Cached_bodyLazyP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_verdict v) =
    CL_FueledM_pure v /\
  (CL_Cached_bodyLazyP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_unknown a1 b1) =
    CL_Cached_bodyTailP_FueledM r env depth mode a1 b1
End

(* Lean: ConLeche.Cached.bodyQ2P  Verify_Cached_DiscC5.lean:678 *)
Definition CL_Cached_bodyQ2P_CheckM_def:
  (CL_Cached_bodyQ2P_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    (SOME (v:bool)) =
    CL_Except_ok v /\
  (CL_Cached_bodyQ2P_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    NONE =
    CL_Except_bind (CL_lazyDeltaReduction_CheckM mode eager r env depth CL_defeqLoopFuel a' b')
      (CL_Cached_bodyLazyP_CheckM r env depth mode)
End

Definition CL_Cached_bodyQ2P_FueledM_def:
  (CL_Cached_bodyQ2P_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    (SOME (v:bool)) =
    CL_FueledM_pure v /\
  (CL_Cached_bodyQ2P_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    NONE =
    CL_FueledM_bind (CL_lazyDeltaReduction_FueledM mode eager r env depth CL_defeqLoopFuel a' b')
      (CL_Cached_bodyLazyP_FueledM r env depth mode)
End

(* Lean: ConLeche.Cached.bodyPIP  Verify_Cached_DiscC5.lean:684 *)
Definition CL_Cached_bodyPIP_CheckM_def:
  (CL_Cached_bodyPIP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_propIrrel_CheckM r env depth a b) (\(r1:bool).
    if r1 then
      CL_Except_ok T
    else
      CL_Except_bind (r.whnfCore T depth a) (\(a':CL_Expr).
      CL_Except_bind (r.whnfCore T depth b) (\(b':CL_Expr).
      CL_Except_bind (CL_quickDefEq_CheckM mode r depth a' b')
        (CL_Cached_bodyQ2P_CheckM r env depth mode eager a' b'))))
End

Definition CL_Cached_bodyPIP_FueledM_def:
  (CL_Cached_bodyPIP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_propIrrel_FueledM r env depth a b)
      (\(r1:bool).
         if r1 then
           CL_FueledM_pure T
         else
           CL_FueledM_bind (r.whnfCore T depth a)
             (\(a':CL_Expr).
                CL_FueledM_bind (r.whnfCore T depth b)
                  (\(b':CL_Expr).
                     CL_FueledM_bind (CL_quickDefEq_FueledM mode r depth a' b')
                       (CL_Cached_bodyQ2P_FueledM r env depth mode eager a' b'))))
End

(* Lean: ConLeche.Cached.bodyQ1P  Verify_Cached_DiscC5.lean:691 *)
Definition CL_Cached_bodyQ1P_CheckM_def:
  (CL_Cached_bodyQ1P_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_Except_ok v /\
  (CL_Cached_bodyQ1P_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_bodyPIP_CheckM r env depth mode eager a b
End

Definition CL_Cached_bodyQ1P_FueledM_def:
  (CL_Cached_bodyQ1P_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_FueledM_pure v /\
  (CL_Cached_bodyQ1P_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_bodyPIP_FueledM r env depth mode eager a b
End

(* Lean: ConLeche.Cached.defeqLazy_eq  Verify_Cached_DiscC5.lean:696 *)
Theorem CL_Cached_defeqLazy_eq_CheckM:
  !(eager:bool) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
    CL_defeqLazy_CheckM mode eager r env depth a b =
      CL_Except_bind (CL_quickDefEq_CheckM mode r depth a b)
        (CL_Cached_bodyQ1P_CheckM r env depth mode eager a b)
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC [CL_defeqLazy_CheckM_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `q1` >>
  Cases_on `q1` >> simp [CL_Cached_bodyQ1P_CheckM_def, CL_Cached_bodyPIP_CheckM_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `proof_irrel` >>
  Cases_on `proof_irrel` >> simp [] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `aa` >> BETA_TAC >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `bb` >> BETA_TAC >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `q2` >>
  Cases_on `q2` >> simp [CL_Cached_bodyQ2P_CheckM_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `lazy_res` >>
  Cases_on `lazy_res` >> simp [CL_Cached_bodyLazyP_CheckM_def, CL_Cached_bodyTailP_CheckM_def]
QED

(* Lean: ConLeche.Cached.ctorRightP  Verify_Cached_DiscC5.lean:702 *)
Definition CL_Cached_ctorRightP_CheckM_def:
  (CL_Cached_ctorRightP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_CheckM mode eager r env depth w b
    | SOME F => CL_Except_ok F
    | NONE => CL_defeqLazy_CheckM mode eager r env depth a b
End

Definition CL_Cached_ctorRightP_FueledM_def:
  (CL_Cached_ctorRightP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_FueledM mode eager r env depth w b
    | SOME F => CL_FueledM_pure F
    | NONE => CL_defeqLazy_FueledM mode eager r env depth a b
End

(* Lean: ConLeche.Cached.ctorLeftP  Verify_Cached_DiscC5.lean:709 *)
Definition CL_Cached_ctorLeftP_CheckM_def:
  (CL_Cached_ctorLeftP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_CheckM mode eager r env depth a w
    | SOME F => CL_Except_ok F
    | NONE => CL_defeqLazy_CheckM mode eager r env depth a b
End

Definition CL_Cached_ctorLeftP_FueledM_def:
  (CL_Cached_ctorLeftP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_FueledM mode eager r env depth a w
    | SOME F => CL_FueledM_pure F
    | NONE => CL_defeqLazy_FueledM mode eager r env depth a b
End

(* Lean: ConLeche.Cached.ctorLeftTP  Verify_Cached_DiscC5.lean:716 *)
Definition CL_Cached_ctorLeftTP_CheckM_def:
  (CL_Cached_ctorLeftTP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_Except_bind (r.whnf depth b) (CL_Cached_ctorLeftP_CheckM r env depth mode eager c a b) /\
  (CL_Cached_ctorLeftTP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_defeqLazy_CheckM mode eager r env depth a b
End

Definition CL_Cached_ctorLeftTP_FueledM_def:
  (CL_Cached_ctorLeftTP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_FueledM_bind (r.whnf depth b) (CL_Cached_ctorLeftP_FueledM r env depth mode eager c a b) /\
  (CL_Cached_ctorLeftTP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_defeqLazy_FueledM mode eager r env depth a b
End

(* Lean: ConLeche.Cached.ctorRightTP  Verify_Cached_DiscC5.lean:721 *)
Definition CL_Cached_ctorRightTP_CheckM_def:
  (CL_Cached_ctorRightTP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_Except_bind (r.whnf depth a) (CL_Cached_ctorRightP_CheckM r env depth mode eager c a b) /\
  (CL_Cached_ctorRightTP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_ctorLeftTP_CheckM r env depth mode eager a b (CL_ctorTargetFor env eager b a)
End

Definition CL_Cached_ctorRightTP_FueledM_def:
  (CL_Cached_ctorRightTP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_FueledM_bind (r.whnf depth a) (CL_Cached_ctorRightP_FueledM r env depth mode eager c a b) /\
  (CL_Cached_ctorRightTP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_ctorLeftTP_FueledM r env depth mode eager a b (CL_ctorTargetFor env eager b a)
End

(* Lean: ConLeche.Cached.defeqBody_eq  Verify_Cached_DiscC5.lean:726 *)
Theorem CL_Cached_defeqBody_eq_CheckM:
  !(eager:bool) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
    CL_defeqBody_CheckM mode eager r env depth a b =
      (if a = b then
         CL_Except_ok T
       else
         CL_Cached_ctorRightTP_CheckM r env depth mode eager a b (CL_ctorTargetFor env eager a b))
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC [CL_defeqBody_CheckM_def] >>
  Cases_on `a = b` >> simp [] >>
  Cases_on `CL_ctorTargetFor env eager a b` >> simp [CL_Cached_ctorRightTP_CheckM_def] >-
   (Cases_on `CL_ctorTargetFor env eager b a` >> simp [CL_Cached_ctorLeftTP_CheckM_def] >>
    AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> simp [CL_Cached_ctorLeftP_CheckM_def]) >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> simp [CL_Cached_ctorRightP_CheckM_def]
QED

(* Lean: ConLeche.Cached.bodyTailI  Verify_Cached_DiscC5.lean:738 *)
Definition CL_Cached_bodyTailI_def:
  (CL_Cached_bodyTailI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a1:CL_Expr)
    (b1:CL_Expr) =
    CL_StateT_bind (CL_Cached_defeqProjPairI mode fe eager lv depth a1 b1) (\(r:bool).
    if r then
      CL_StateT_pure T
    else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
      CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
    else
      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth a1) (\(a2:CL_Expr).
      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth b1) (\(b2:CL_Expr).
      if a2 = a1 /\ b2 = b1 then
        CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
      else
        CL_Cached_defeqI mode fe eager lv depth a2 b2)))
End

(* Lean: ConLeche.Cached.bodyLazyI  Verify_Cached_DiscC5.lean:749 *)
Definition CL_Cached_bodyLazyI_def:
  (CL_Cached_bodyLazyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_LazyRes -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (CL_LazyRes_verdict v) =
    CL_StateT_pure v /\
  (CL_Cached_bodyLazyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_LazyRes -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (CL_LazyRes_unknown a1 b1) =
    CL_Cached_bodyTailI mode fe eager lv depth a1 b1
End

(* Lean: ConLeche.Cached.bodyQ2I  Verify_Cached_DiscC5.lean:755 *)
Definition CL_Cached_bodyQ2I_def:
  (CL_Cached_bodyQ2I : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a':CL_Expr)
    (b':CL_Expr)
    (SOME (v:bool)) =
    CL_StateT_pure v /\
  (CL_Cached_bodyQ2I : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a':CL_Expr)
    (b':CL_Expr)
    NONE =
    CL_StateT_bind (CL_Cached_lazyDeltaReductionI mode fe eager lv depth CL_defeqLoopFuel a' b')
      (CL_Cached_bodyLazyI mode fe eager lv depth)
End

(* Lean: ConLeche.Cached.bodyPII  Verify_Cached_DiscC5.lean:762 *)
Definition CL_Cached_bodyPII_def:
  (CL_Cached_bodyPII : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_StateT_bind (CL_Cached_propIrrelI mode fe eager lv depth a b) (\(r:bool).
    if r then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a) (\(a':CL_Expr).
      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b) (\(b':CL_Expr).
      CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a' b')
        (CL_Cached_bodyQ2I mode fe eager lv depth a' b'))))
End

(* Lean: ConLeche.Cached.bodyQ1I  Verify_Cached_DiscC5.lean:770 *)
Definition CL_Cached_bodyQ1I_def:
  (CL_Cached_bodyQ1I : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_StateT_pure v /\
  (CL_Cached_bodyQ1I : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> bool option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_bodyPII mode fe eager lv depth a b
End

(* Lean: ConLeche.Cached.defeqLazyI_eq  Verify_Cached_DiscC5.lean:776 *)
Theorem CL_Cached_defeqLazyI_eq:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (depth:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_defeqLazyI mode fe eager lv depth a b =
         CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a b)
           (CL_Cached_bodyQ1I mode fe eager lv depth a b))
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [CL_Cached_defeqLazyI_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `q1` >>
  Cases_on `q1` >> simp [CL_Cached_bodyQ1I_def, CL_Cached_bodyPII_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `proof_irrel` >>
  Cases_on `proof_irrel` >> simp [] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `aa` >> BETA_TAC >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `bb` >> BETA_TAC >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `q2` >>
  Cases_on `q2` >> simp [CL_Cached_bodyQ2I_def] >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac `lazy_res` >>
  Cases_on `lazy_res` >> simp [CL_Cached_bodyLazyI_def, CL_Cached_bodyTailI_def]
QED

(* Lean: ConLeche.Cached.ctorRightI  Verify_Cached_DiscC5.lean:783 *)
Definition CL_Cached_ctorRightI_def:
  (CL_Cached_ctorRightI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_Cached_ctorHeadAgainstC fe c w of
      SOME T => CL_Cached_defeqLazyI mode fe eager lv depth w b
    | SOME F => CL_StateT_pure F
    | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b
End

(* Lean: ConLeche.Cached.ctorLeftI  Verify_Cached_DiscC5.lean:791 *)
Definition CL_Cached_ctorLeftI_def:
  (CL_Cached_ctorLeftI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_Cached_ctorHeadAgainstC fe c w of
      SOME T => CL_Cached_defeqLazyI mode fe eager lv depth a w
    | SOME F => CL_StateT_pure F
    | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b
End

(* Lean: ConLeche.Cached.ctorLeftTI  Verify_Cached_DiscC5.lean:799 *)
Definition CL_Cached_ctorLeftTI_def:
  (CL_Cached_ctorLeftTI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Name option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b)
      (CL_Cached_ctorLeftI mode fe eager lv depth c a b) /\
  (CL_Cached_ctorLeftTI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Name option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_defeqLazyI mode fe eager lv depth a b
End

(* Lean: ConLeche.Cached.ctorRightTI  Verify_Cached_DiscC5.lean:805 *)
Definition CL_Cached_ctorRightTI_def:
  (CL_Cached_ctorRightTI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Name option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth a)
      (CL_Cached_ctorRightI mode fe eager lv depth c a b) /\
  (CL_Cached_ctorRightTI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Name option -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_ctorLeftTI mode fe eager lv depth a b (CL_Cached_ctorTargetForC fe eager b a)
End

(* Lean: ConLeche.Cached.defeqBodyI_eq  Verify_Cached_DiscC5.lean:811 *)
Theorem CL_Cached_defeqBodyI_eq:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (depth:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_defeqBodyI mode fe eager lv depth a b =
         (if a = b then
            CL_StateT_pure T
          else
            CL_Cached_ctorRightTI mode fe eager lv depth a b (CL_Cached_ctorTargetForC fe eager a b)))
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [CL_Cached_defeqBodyI_def] >>
  Cases_on `a = b` >> simp [] >>
  Cases_on `CL_Cached_ctorTargetForC fe eager a b` >> simp [CL_Cached_ctorRightTI_def] >-
   (Cases_on `CL_Cached_ctorTargetForC fe eager b a` >> simp [CL_Cached_ctorLeftTI_def] >>
    AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> simp [CL_Cached_ctorLeftI_def]) >>
  AP_TERM_TAC >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> simp [CL_Cached_ctorRightI_def]
QED
