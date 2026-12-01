Theory CL3_Verify_Cached_DiscC5_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CL_Kernel_Expr_2
  CLT3_Kernel_Core CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CLT_Kernel_Name CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5
  CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7 CL3_Verify_Cached_DiscC2_8 CL3_Verify_Cached_DiscC2_9
  CL3_Kernel_CoreDefs_1 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3
  CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6 CL3_Verify_Cached_DiscC5_7
  CL3_Verify_Cached_DiscC5_8 CL3_Verify_Cached_DiscC5_9 CL3_Verify_Cached_DiscC5_10 CL3_Verify_Cached_DiscC5_11
  CL3_Verify_Cached_DiscC5_12 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.bodyTailP *)
Definition CL_Cached_bodyTailP_PairM_def:
  (CL_Cached_bodyTailP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (a1:CL_Expr)
    (b1:CL_Expr) =
    CL_PairM_bind (CL_defeqProjPair_PairM mode r env depth a1 b1)
      (\(r1:bool).
         if r1 then
           CL_PairM_pure T
         else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
           CL_defeqStuck_PairM mode r env depth a1 b1
         else
           CL_PairM_bind (r.whnfCore F depth a1)
             (\(a2:CL_Expr).
                CL_PairM_bind (r.whnfCore F depth b1)
                  (\(b2:CL_Expr).
                     if a2 = a1 /\ b2 = b1 then
                       CL_defeqStuck_PairM mode r env depth a1 b1
                     else
                       r.defeq depth a2 b2)))
End

(* Aux: added instances of ConLeche.Cached.bodyLazyP *)
Definition CL_Cached_bodyLazyP_PairM_def:
  (CL_Cached_bodyLazyP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_verdict v) =
    CL_PairM_pure v /\
  (CL_Cached_bodyLazyP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> CL_LazyRes -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (CL_LazyRes_unknown a1 b1) =
    CL_Cached_bodyTailP_PairM r env depth mode a1 b1
End

(* Aux: added instances of ConLeche.Cached.bodyQ2P *)
Definition CL_Cached_bodyQ2P_PairM_def:
  (CL_Cached_bodyQ2P_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    (SOME (v:bool)) =
    CL_PairM_pure v /\
  (CL_Cached_bodyQ2P_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a':CL_Expr)
    (b':CL_Expr)
    NONE =
    CL_PairM_bind (CL_lazyDeltaReduction_PairM mode eager r env depth CL_defeqLoopFuel a' b')
      (CL_Cached_bodyLazyP_PairM r env depth mode)
End

(* Aux: added instances of ConLeche.Cached.bodyPIP *)
Definition CL_Cached_bodyPIP_PairM_def:
  (CL_Cached_bodyPIP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_propIrrel_PairM r env depth a b)
      (\(r1:bool).
         if r1 then
           CL_PairM_pure T
         else
           CL_PairM_bind (r.whnfCore T depth a)
             (\(a':CL_Expr).
                CL_PairM_bind (r.whnfCore T depth b)
                  (\(b':CL_Expr).
                     CL_PairM_bind (CL_quickDefEq_PairM mode r depth a' b')
                       (CL_Cached_bodyQ2P_PairM r env depth mode eager a' b'))))
End

(* Aux: added instances of ConLeche.Cached.bodyQ1P *)
Definition CL_Cached_bodyQ1P_PairM_def:
  (CL_Cached_bodyQ1P_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (v:bool)) =
    CL_PairM_pure v /\
  (CL_Cached_bodyQ1P_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> bool option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_bodyPIP_PairM r env depth mode eager a b
End

(* Aux: added instances of ConLeche.Cached.defeqLazy_eq *)
Theorem CL_Cached_defeqLazy_eq_FueledM:
  !(eager:bool) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_defeqLazy_FueledM mode eager r env depth a b =
         CL_FueledM_bind (CL_quickDefEq_FueledM mode r depth a b)
           (CL_Cached_bodyQ1P_FueledM r env depth mode eager a b))
Proof
  rw [CL_defeqLazy_FueledM_def] >> AP_TERM_TAC >>
  irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyQ1P_FueledM_def, CL_Cached_bodyPIP_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >> simp [] >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyQ2P_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyLazyP_FueledM_def, CL_Cached_bodyTailP_FueledM_def]
QED

Theorem CL_Cached_defeqLazy_eq_PairM:
  !(eager:bool) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_defeqLazy_PairM mode eager r env depth a b =
         CL_PairM_bind (CL_quickDefEq_PairM mode r depth a b)
           (CL_Cached_bodyQ1P_PairM r env depth mode eager a b))
Proof
  rw [CL_defeqLazy_PairM_def] >> AP_TERM_TAC >>
  irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyQ1P_PairM_def, CL_Cached_bodyPIP_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >> simp [] >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyQ2P_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> Cases >>
  simp [CL_Cached_bodyLazyP_PairM_def, CL_Cached_bodyTailP_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.ctorRightP *)
Definition CL_Cached_ctorRightP_PairM_def:
  (CL_Cached_ctorRightP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_PairM mode eager r env depth w b
    | SOME F => CL_PairM_pure F
    | NONE => CL_defeqLazy_PairM mode eager r env depth a b
End

(* Aux: added instances of ConLeche.Cached.ctorLeftP *)
Definition CL_Cached_ctorLeftP_PairM_def:
  (CL_Cached_ctorLeftP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Name -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (c:CL_Name)
    (a:CL_Expr)
    (b:CL_Expr)
    (w:CL_Expr) =
    case CL_ctorHeadAgainst env c w of
      SOME T => CL_defeqLazy_PairM mode eager r env depth a w
    | SOME F => CL_PairM_pure F
    | NONE => CL_defeqLazy_PairM mode eager r env depth a b
End

(* Aux: added instances of ConLeche.Cached.ctorLeftTP *)
Definition CL_Cached_ctorLeftTP_PairM_def:
  (CL_Cached_ctorLeftTP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_PairM_bind (r.whnf depth b) (CL_Cached_ctorLeftP_PairM r env depth mode eager c a b) /\
  (CL_Cached_ctorLeftTP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_defeqLazy_PairM mode eager r env depth a b
End

(* Aux: added instances of ConLeche.Cached.ctorRightTP *)
Definition CL_Cached_ctorRightTP_PairM_def:
  (CL_Cached_ctorRightTP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    (SOME (c:CL_Name)) =
    CL_PairM_bind (r.whnf depth a) (CL_Cached_ctorRightP_PairM r env depth mode eager c a b) /\
  (CL_Cached_ctorRightTP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_CheckMode -> bool -> CL_Expr -> CL_Expr -> CL_Name option -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mode:CL_CheckMode)
    (eager:bool)
    (a:CL_Expr)
    (b:CL_Expr)
    NONE =
    CL_Cached_ctorLeftTP_PairM r env depth mode eager a b (CL_ctorTargetFor env eager b a)
End

(* Aux: added instances of ConLeche.Cached.defeqBody_eq *)
Theorem CL_Cached_defeqBody_eq_FueledM:
  !(eager:bool) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_defeqBody_FueledM mode eager r env depth a b =
         (if a = b then
            CL_FueledM_pure T
          else
            CL_Cached_ctorRightTP_FueledM r env depth mode eager a b (CL_ctorTargetFor env eager a b)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  Cases_on `a = b` >> simp [CL_defeqBody_FueledM_def] >>
  Cases_on `CL_ctorTargetFor env eager a b` >>
  Cases_on `CL_ctorTargetFor env eager b a` >>
  simp [CL_Cached_ctorRightTP_FueledM_def, CL_Cached_ctorLeftTP_FueledM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  simp [CL_Cached_ctorLeftP_FueledM_def, CL_Cached_ctorRightP_FueledM_def]
QED

Theorem CL_Cached_defeqBody_eq_PairM:
  !(eager:bool) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_defeqBody_PairM mode eager r env depth a b =
         (if a = b then
            CL_PairM_pure T
          else
            CL_Cached_ctorRightTP_PairM r env depth mode eager a b (CL_ctorTargetFor env eager a b)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  Cases_on `a = b` >> simp [CL_defeqBody_PairM_def] >>
  Cases_on `CL_ctorTargetFor env eager a b` >>
  Cases_on `CL_ctorTargetFor env eager b a` >>
  simp [CL_Cached_ctorRightTP_PairM_def, CL_Cached_ctorLeftTP_PairM_def] >>
  AP_TERM_TAC >> irule EQ_EXT >> gen_tac >> BETA_TAC >>
  simp [CL_Cached_ctorLeftP_PairM_def, CL_Cached_ctorRightP_PairM_def]
QED

(* Fuel witnesses for sequential runs can be raised to a common bound. *)
Theorem disc5_runs_bind[local]:
  CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def] >>
  strip_tac >> rename1 `x f1 = CL_Except_ok a` >>
  rename1 `k a f2 = CL_Except_ok b` >>
  qexists_tac `MAX f1 f2` >> simp [CL_Except_bind_ok] >> qexists_tac `a` >>
  `f1 <= MAX f1 f2` by simp [arithmeticTheory.MAX_LE] >>
  `f2 <= MAX f1 f2` by simp [arithmeticTheory.MAX_LE] >>
  res_tac >> simp []
QED

Theorem disc5_fueled_fields[local]:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d a b)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> rpt (conj_tac ORELSE strip_tac) >>
  TRY (FIRST (map (fn th => irule th >> qexists_tac `f` >> simp [] >> NO_TAC)
    [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
     CL_isDefEqCore_mono, CL_inferTypeIO_mono])) >>
  qspecl_then [`mode`,`eager`,`env`,`f`,`f'`] mp_tac CL_pureFns_mono >>
  simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def] >> metis_tac []
QED

val disc5_laws = CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: CONJUNCTS disc5_fueled_fields;
fun disc5_ok_tac rules =
  rpt (FIRST [simp (rules @ disc5_laws) >> NO_TAC,
              irule CL_FueledM_ok_bind >> conj_tac, gen_tac, conj_tac,
              CHANGED_TAC (simp []), BasicProvers.TOP_CASE_TAC, IF_CASES_TAC]);

Theorem disc5_ok_defEqList[local]:
  !x3 x1 x2 x4. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  Induct_on `x3` >> Cases_on `x4` >>
  simp [CL_defEqList_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_defeqSpine[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_defeqSpine_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_defeqSpine_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defEqList]
QED

Theorem disc5_ok_defeqBindersInner[local]:
  !x0 x2 x3 x4 x5. CL_FueledM_ok (CL_defeqBindersInner_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5)
Proof
  rpt gen_tac >>
  simp [Once CL_defeqBindersInner_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_defeqDomain[local]:
  !x1 x2 x3 x4 x5. CL_FueledM_ok (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4 x5)
Proof
  rpt gen_tac >>
  simp [Once CL_defeqDomain_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_defeqBinders[local]:
  !x3 x0 x2 x4 x5 x6 x7 x8 x9. CL_FueledM_ok (CL_defeqBinders_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5 x6 x7 x8 x9)
Proof
  Induct_on `x3` >>
  simp [Once CL_defeqBinders_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defeqBindersInner, disc5_ok_defeqDomain]
QED

Theorem disc5_ok_liftFueled[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem disc5_ok_quickDefEq[local]:
  !x0 x2 x3 x4. CL_FueledM_ok (CL_quickDefEq_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4)
Proof
  Cases_on `x3` >> Cases_on `x4` >>
  simp [CL_quickDefEq_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defeqBinders, disc5_ok_liftFueled]
QED

Theorem disc5_ok_deltaQuick[local]:
  !x0 x2 x3 x4. CL_FueledM_ok (CL_deltaQuick_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_deltaQuick_FueledM_def] >>
  disc5_ok_tac [disc5_ok_quickDefEq]
QED

Theorem disc5_ok_tryUnfoldProjApp[local]:
  !x1 x2. CL_FueledM_ok (CL_tryUnfoldProjApp_FueledM (CL_fueledFns mode eager env) x1 x2)
Proof
  rpt gen_tac >>
  simp [Once CL_tryUnfoldProjApp_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_lazyDeltaStep[local]:
  !x0 x2 x3 x4 x5. CL_FueledM_ok (CL_lazyDeltaStep_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5)
Proof
  rpt gen_tac >>
  simp [Once CL_lazyDeltaStep_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defeqSpine, disc5_ok_deltaQuick, disc5_ok_tryUnfoldProjApp]
QED

Theorem disc5_ok_projLitToCtor[local]:
  !x1 x2 x3. CL_FueledM_ok (CL_projLitToCtor_FueledM (CL_fueledFns mode eager env) x1 x2 x3)
Proof
  Cases_on `x3` >> simp (CL_projLitToCtor_FueledM_def :: disc5_laws) >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >>
  simp (CL_projLitToCtor_FueledM_def :: disc5_laws) >> disc5_ok_tac []
QED

Theorem disc5_ok_reduceProjCore[local]:
  !x0 x2 x3 x4 x5 x6. CL_FueledM_ok (CL_reduceProjCore_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5 x6)
Proof
  rpt gen_tac >>
  simp [Once CL_reduceProjCore_FueledM_def] >>
  disc5_ok_tac [disc5_ok_projLitToCtor]
QED

Theorem disc5_ok_lazyDeltaProjReduction[local]:
  !x6 x0 x2 x3 x4 x5 x7 x8. CL_FueledM_ok (CL_lazyDeltaProjReduction_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5 x6 x7 x8)
Proof
  Induct_on `x6` >>
  simp [Once CL_lazyDeltaProjReduction_FueledM_def] >>
  disc5_ok_tac [disc5_ok_lazyDeltaStep, disc5_ok_reduceProjCore]
QED

Theorem disc5_ok_defeqProjPair[local]:
  !x0 x2 x3 x4 x5. CL_FueledM_ok (CL_defeqProjPair_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5)
Proof
  Cases_on `x4` >> Cases_on `x5` >>
  simp [CL_defeqProjPair_FueledM_def] >>
  disc5_ok_tac [disc5_ok_lazyDeltaProjReduction]
QED

Theorem disc5_ok_defeqOffset[local]:
  !x1 x2 x3. CL_FueledM_ok (CL_defeqOffset_FueledM (CL_fueledFns mode eager env) x1 x2 x3)
Proof
  rpt gen_tac >>
  simp [Once CL_defeqOffset_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_reduceNat[local]:
  !x1 x2 x3. CL_FueledM_ok (CL_reduceNat_FueledM (CL_fueledFns mode eager env) x1 x2 x3)
Proof
  rpt gen_tac >> Cases_on `x3` >> simp (CL_reduceNat_FueledM_def :: disc5_laws) >>
  rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app fnn _)` >>
  Cases_on `fnn` >> simp (CL_reduceNat_FueledM_def :: disc5_laws) >>
  TRY (rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app (CL_Expr_app g _) _)` >>
       Cases_on `g` >> simp (CL_reduceNat_FueledM_def :: disc5_laws)) >>
  rename1 `CL_Expr_const n us` >> Cases_on `us` >>
  simp [CL_reduceNat_FueledM_def] >> disc5_ok_tac []
QED

Theorem disc5_ok_lazyDeltaReduction[local]:
  !x5 x0 x1 x3 x4 x6 x7. CL_FueledM_ok (CL_lazyDeltaReduction_FueledM x0 x1 (CL_fueledFns mode eager env) x3 x4 x5 x6 x7)
Proof
  Induct_on `x5` >>
  simp [Once CL_lazyDeltaReduction_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defeqOffset, disc5_ok_lazyDeltaStep, disc5_ok_reduceNat]
QED

Theorem disc5_ok_propIrrel[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_propIrrel_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_propIrrel_FueledM_def] >>
  disc5_ok_tac [disc5_ok_liftFueled]
QED

Theorem disc5_ok_etaCert[local]:
  !x0 x2 x3 x4 x5 x6. CL_FueledM_ok (CL_etaCert_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5 x6)
Proof
  rpt gen_tac >>
  simp [Once CL_etaCert_FueledM_def] >>
  disc5_ok_tac []
QED

Theorem disc5_ok_proofIrrel[local]:
  !x1 x2 x3. CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) x1 x2 x3)
Proof
  rpt gen_tac >>
  simp [Once CL_proofIrrel_FueledM_def] >>
  disc5_ok_tac [disc5_ok_liftFueled]
QED

Theorem disc5_ok_structEtaCertWith[local]:
  !x1 x2 x3 x4 x5. CL_FueledM_ok (CL_structEtaCertWith_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4 x5)
Proof
  rpt gen_tac >>
  simp [Once CL_structEtaCertWith_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defEqList, disc5_ok_liftFueled]
QED

Theorem disc5_ok_structEtaFull[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_structEtaFull_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_structEtaFull_FueledM_def] >>
  disc5_ok_tac [disc5_ok_structEtaCertWith]
QED

Theorem disc5_ok_structEtaExpand[local]:
  !x2 x1 x3 x4 x5 x6. CL_FueledM_ok (CL_structEtaExpand_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4 x5 x6)
Proof
  Induct_on `x2` >> simp [Once CL_structEtaExpand_FueledM_def, disc5_ok_structEtaFull] >>
  Cases_on `x6` >> simp [Once CL_structEtaExpand_FueledM_def, CL_FueledM_ok_pure]
QED

Theorem disc5_ok_structEtaCert[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_structEtaCert_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_structEtaCert_FueledM_def] >>
  disc5_ok_tac [disc5_ok_structEtaExpand, disc5_ok_structEtaFull]
QED

Theorem disc5_ok_isPropType[local]:
  !x1 x2. CL_FueledM_ok (CL_isPropType_FueledM (CL_fueledFns mode eager env) x1 x2)
Proof
  rpt gen_tac >>
  simp [Once CL_isPropType_FueledM_def] >>
  disc5_ok_tac [disc5_ok_liftFueled]
QED

Theorem disc5_ok_unitLikeFields[local]:
  (!d e. CL_FueledM_ok (ul d e)) ==>
  !n d e. CL_FueledM_ok (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d e)
Proof
  strip_tac >> Induct >> simp [Once CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  gen_tac >> Cases >> simp [Once CL_unitLikeFields_FueledM_def] >>
  disc5_ok_tac [disc5_ok_isPropType]
QED

Theorem disc5_ok_unitLikeStruct[local]:
  (!d e. CL_FueledM_ok (ul d e)) ==>
  !E d e. CL_FueledM_ok (CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul E d e)
Proof
  strip_tac >> rpt gen_tac >> simp [CL_unitLikeStruct_FueledM_def] >>
  disc5_ok_tac [disc5_ok_unitLikeFields]
QED

Theorem disc5_ok_unitLikeLoop[local]:
  !n E d e. CL_FueledM_ok (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) E n d e)
Proof
  Induct >> simp [Once CL_unitLikeLoop_FueledM_def] >>
  disc5_ok_tac [disc5_ok_unitLikeStruct]
QED

Theorem disc5_ok_structUnitCert[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_structUnitCert_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_structUnitCert_FueledM_def] >>
  disc5_ok_tac [disc5_ok_unitLikeLoop]
QED

Theorem disc5_ok_stuckIrrel[local]:
  !x1 x2 x3 x4. CL_FueledM_ok (CL_stuckIrrel_FueledM (CL_fueledFns mode eager env) x1 x2 x3 x4)
Proof
  rpt gen_tac >>
  simp [Once CL_stuckIrrel_FueledM_def] >>
  disc5_ok_tac [disc5_ok_proofIrrel, disc5_ok_structEtaCert, disc5_ok_structUnitCert]
QED

Theorem disc5_ok_defeqStuck[local]:
  !x0 x2 x3 x4 x5. CL_FueledM_ok (CL_defeqStuck_FueledM x0 (CL_fueledFns mode eager env) x2 x3 x4 x5)
Proof
  Cases_on `x4` >> Cases_on `x5` >>
  simp [CL_defeqStuck_FueledM_def] >>
  disc5_ok_tac [disc5_ok_defEqList, disc5_ok_etaCert, disc5_ok_liftFueled, disc5_ok_stuckIrrel]
QED

Theorem disc5_runs_unique[local]:
  CL_FueledM_ok m /\ CL_Cached_Runs m a /\ CL_Cached_Runs m b ==> a = b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_ok_def] >> strip_tac >>
  rename1 `m f1 = CL_Except_ok a` >> rename1 `m f2 = CL_Except_ok b` >>
  `f1 <= MAX f1 f2` by simp [MAX_LE] >> `f2 <= MAX f1 f2` by simp [MAX_LE] >>
  res_tac >> gvs []
QED

Theorem disc5_runs_bind_eq[local]:
  !m a k. CL_Cached_Runs m a ==>
    CL_FueledM_ok m /\ CL_FueledM_ok (k a) ==>
    !b. (CL_Cached_Runs (CL_FueledM_bind m k) b <=> CL_Cached_Runs (k a) b)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> eq_tac
  >- (simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
      strip_tac >>
      metis_tac [disc5_runs_unique, CL_Cached_Runs_def]) >>
  metis_tac [disc5_runs_bind]
QED

val disc5_run = SIMP_RULE bool_ss [CL_Triple_CheckCM_run];
fun disc5_step th = drule_all_then strip_assume_tac (disc5_run th);
val disc5_st_bind = qpat_x_assum `CL_StateT_bind _ _ _ = _`
  (strip_assume_tac o SIMP_RULE bool_ss [Once CL_StateT_bind_ok]);
val disc5_ok_rules = [disc5_ok_defeqProjPair, disc5_ok_defeqStuck, disc5_ok_lazyDeltaReduction,
                      disc5_ok_propIrrel, disc5_ok_quickDefEq];
Theorem disc5_ok_defeqLazy[local]:
  CL_FueledM_ok (CL_defeqLazy_FueledM mode eager (CL_fueledFns mode eager env) env d a b)
Proof
  simp [CL_defeqLazy_FueledM_def] >> disc5_ok_tac disc5_ok_rules
QED

Theorem disc5_ok_bodyTailP[local]:
  CL_FueledM_ok (CL_Cached_bodyTailP_FueledM (CL_fueledFns mode eager env) env d mode a b)
Proof
  simp [CL_Cached_bodyTailP_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_rules)
QED

Theorem disc5_ok_bodyLazyP[local]:
  CL_FueledM_ok (CL_Cached_bodyLazyP_FueledM (CL_fueledFns mode eager env) env d mode lr)
Proof
  Cases_on `lr` >> simp [CL_Cached_bodyLazyP_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_rules)
QED

Theorem disc5_ok_bodyQ2P[local]:
  CL_FueledM_ok (CL_Cached_bodyQ2P_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
Proof
  Cases_on `oo` >> simp [CL_Cached_bodyQ2P_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_bodyLazyP :: disc5_ok_rules)
QED

Theorem disc5_ok_bodyPIP[local]:
  CL_FueledM_ok (CL_Cached_bodyPIP_FueledM (CL_fueledFns mode eager env) env d mode eager a b)
Proof
  simp [CL_Cached_bodyPIP_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_bodyLazyP :: disc5_ok_bodyQ2P :: disc5_ok_rules)
QED

Theorem disc5_ok_bodyQ1P[local]:
  CL_FueledM_ok (CL_Cached_bodyQ1P_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
Proof
  Cases_on `oo` >> simp [CL_Cached_bodyQ1P_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_bodyLazyP :: disc5_ok_bodyQ2P :: disc5_ok_bodyPIP :: disc5_ok_rules)
QED

Theorem disc5_ok_ctorLeftP[local]:
  CL_FueledM_ok (CL_Cached_ctorLeftP_FueledM (CL_fueledFns mode eager env) env d mode eager c a b w)
Proof
  simp [CL_Cached_ctorLeftP_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_bodyLazyP :: disc5_ok_bodyQ2P :: disc5_ok_bodyPIP :: disc5_ok_bodyQ1P :: disc5_ok_rules)
QED

Theorem disc5_ok_ctorRightP[local]:
  CL_FueledM_ok (CL_Cached_ctorRightP_FueledM (CL_fueledFns mode eager env) env d mode eager c a b w)
Proof
  simp [CL_Cached_ctorRightP_FueledM_def] >>
  disc5_ok_tac (disc5_ok_defeqLazy :: disc5_ok_bodyTailP :: disc5_ok_bodyLazyP :: disc5_ok_bodyQ2P :: disc5_ok_bodyPIP :: disc5_ok_bodyQ1P :: disc5_ok_ctorLeftP :: disc5_ok_rules)
QED

val disc5_ok_conts = [disc5_ok_bodyTailP,
  disc5_ok_bodyLazyP,
  disc5_ok_bodyQ2P,
  disc5_ok_bodyPIP,
  disc5_ok_bodyQ1P,
  disc5_ok_ctorLeftP,
  disc5_ok_ctorRightP];
val disc5_lazy_p = SIMP_RULE (srw_ss()) [disc5_fueled_fields]
  (Q.SPECL [`eager`, `CL_fueledFns mode eager env`] CL_Cached_defeqLazy_eq_FueledM);
val disc5_body_p = SIMP_RULE (srw_ss()) [disc5_fueled_fields]
  (Q.SPECL [`eager`, `CL_fueledFns mode eager env`] CL_Cached_defeqBody_eq_FueledM);
fun disc5_reduce (asl,w) =
  let val run = find_term (can (match_term ``CL_Cached_Runs (CL_FueledM_bind x k) b``)) w
      val [m,_] = snd (strip_comb run)
      val [x,k] = snd (strip_comb m)
      fun from t = case strip_comb t of (c,[y,_]) =>
        same_const c ``CL_Cached_Runs`` andalso aconv x y | _ => false
      val h = valOf (List.find from asl)
      val [_,a] = snd (strip_comb h)
      val th = MP (ISPECL [x,a,k] disc5_runs_bind_eq) (ASSUME h)
      val mono = prove (fst (dest_imp (concl th)),
        disc5_ok_tac (disc5_ok_conts @ disc5_ok_rules))
  in simp [MP th mono] (asl,w) end;

(* Lean: ConLeche.Cached.bodyTailC_spec  Verify_Cached_DiscC5.lean:818 *)
Theorem CL_Cached_bodyTailC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_bodyTailI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_Cached_bodyTailP_FueledM (CL_fueledFns mode eager env) env d mode a b) v))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_bodyTailI_def, CL_Cached_bodyTailP_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  disc5_st_bind >> disc5_step CL_Cached_defeqProjPairC_spec >> disc5_reduce >>
  IF_CASES_TAC >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  IF_CASES_TAC >> gvs []
  >- (disc5_step CL_Cached_defeqStuckC_spec >> simp []) >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnfCore_spec >> disc5_reduce >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnfCore_spec >> disc5_reduce >>
  IF_CASES_TAC >> gvs [] >>
  FIRST [disc5_step CL_Cached_defeqStuckC_spec, disc5_step CL_Cached_SSimC_defeq_spec] >> simp []
QED

(* Lean: ConLeche.Cached.bodyLazyC_spec  Verify_Cached_DiscC5.lean:827 *)
Theorem CL_Cached_bodyLazyC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       (!(lr:CL_LazyRes).
          CL_Cached_LazyPairWS d lr ==>
          CL_Triple_CheckCM (CL_Cached_bodyLazyI mode (CL_mkFEnv env) eager f d lr)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs (CL_Cached_bodyLazyP_FueledM (CL_fueledFns mode eager env) env d mode lr) v)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> Cases >>
  simp [CL_Triple_CheckCM_run, CL_Cached_bodyLazyI_def, CL_Cached_bodyLazyP_FueledM_def,
        CL_Cached_LazyPairWS_def, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_bodyTailC_spec]
QED

(* Lean: ConLeche.Cached.bodyQ2C_spec  Verify_Cached_DiscC5.lean:835 *)
Theorem CL_Cached_bodyQ2C_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       (!(oo:bool option).
          CL_Triple_CheckCM (CL_Cached_bodyQ2I mode (CL_mkFEnv env) eager f d a b oo)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs
                 (CL_Cached_bodyQ2P_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> Cases >>
  simp [CL_Triple_CheckCM_run, CL_Cached_bodyQ2I_def, CL_Cached_bodyQ2P_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  rpt (gen_tac ORELSE disch_tac) >>
  disc5_st_bind >> disc5_step CL_Cached_lazyDeltaReductionC_spec >> disc5_reduce >>
  disc5_step CL_Cached_bodyLazyC_spec >> simp []
QED

(* Lean: ConLeche.Cached.bodyPIC_spec  Verify_Cached_DiscC5.lean:844 *)
Theorem CL_Cached_bodyPIC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_bodyPII mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_Cached_bodyPIP_FueledM (CL_fueledFns mode eager env) env d mode eager a b) v))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_bodyPII_def, CL_Cached_bodyPIP_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  disc5_st_bind >> disc5_step CL_Cached_propIrrelC_spec >> disc5_reduce >>
  IF_CASES_TAC >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnfCore_spec >> disc5_reduce >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnfCore_spec >> disc5_reduce >>
  disc5_st_bind >> disc5_step CL_Cached_quickDefEqC_spec >> disc5_reduce >>
  disc5_step CL_Cached_bodyQ2C_spec >> simp []
QED

(* Lean: ConLeche.Cached.bodyQ1C_spec  Verify_Cached_DiscC5.lean:853 *)
Theorem CL_Cached_bodyQ1C_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       (!(oo:bool option).
          CL_Triple_CheckCM (CL_Cached_bodyQ1I mode (CL_mkFEnv env) eager f d a b oo)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs
                 (CL_Cached_bodyQ1P_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >> Cases >>
  simp [CL_Triple_CheckCM_run, CL_Cached_bodyQ1I_def, CL_Cached_bodyQ1P_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_bodyPIC_spec]
QED

(* Lean: ConLeche.Cached.defeqLazyC_spec  Verify_Cached_DiscC5.lean:862 *)
Theorem CL_Cached_defeqLazyC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqLazyI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqLazy_FueledM mode eager (CL_fueledFns mode eager env) env d a b) v))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_defeqLazyI_eq, disc5_lazy_p, CL_FEnv_ok_mkFEnv] >>
  rpt (gen_tac ORELSE disch_tac) >>
  disc5_st_bind >> disc5_step CL_Cached_quickDefEqC_spec >> disc5_reduce >>
  disc5_step CL_Cached_bodyQ1C_spec >> simp []
QED

(* Lean: ConLeche.Cached.ctorRightC_spec  Verify_Cached_DiscC5.lean:871 *)
Theorem CL_Cached_ctorRightC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (c:CL_Name) (a:CL_Expr) (b:CL_Expr) (w:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d w ==>
       CL_Triple_CheckCM (CL_Cached_ctorRightI mode (CL_mkFEnv env) eager f d c a b w)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_Cached_ctorRightP_FueledM (CL_fueledFns mode eager env) env d mode eager c a b w)
              v))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_ctorHeadAgainst env c w` >> TRY (Cases_on `x:bool`) >>
  simp [CL_Triple_CheckCM_run, CL_Cached_ctorRightI_def,
        CL_Cached_ctorRightP_FueledM_def, CL_Cached_ctorHeadAgainstC_eq,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_defeqLazyC_spec]
QED

(* Lean: ConLeche.Cached.ctorLeftC_spec  Verify_Cached_DiscC5.lean:880 *)
Theorem CL_Cached_ctorLeftC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (c:CL_Name) (a:CL_Expr) (b:CL_Expr) (w:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d w ==>
       CL_Triple_CheckCM (CL_Cached_ctorLeftI mode (CL_mkFEnv env) eager f d c a b w)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_Cached_ctorLeftP_FueledM (CL_fueledFns mode eager env) env d mode eager c a b w)
              v))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_ctorHeadAgainst env c w` >> TRY (Cases_on `x:bool`) >>
  simp [CL_Triple_CheckCM_run, CL_Cached_ctorLeftI_def,
        CL_Cached_ctorLeftP_FueledM_def, CL_Cached_ctorHeadAgainstC_eq,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_defeqLazyC_spec]
QED

(* Lean: ConLeche.Cached.ctorLeftTC_spec  Verify_Cached_DiscC5.lean:889 *)
Theorem CL_Cached_ctorLeftTC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       (!(oo:CL_Name option).
          CL_Triple_CheckCM (CL_Cached_ctorLeftTI mode (CL_mkFEnv env) eager f d a b oo)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs
                 (CL_Cached_ctorLeftTP_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> Cases >>
  simp [CL_Triple_CheckCM_run, CL_Cached_ctorLeftTI_def, CL_Cached_ctorLeftTP_FueledM_def,
        CL_Cached_ctorTargetForC_eq] >>
  rpt (gen_tac ORELSE disch_tac) >-
    (disc5_step CL_Cached_defeqLazyC_spec >> simp []) >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnf_spec >> disc5_reduce >>
  disc5_step CL_Cached_ctorLeftC_spec >> simp []
QED

(* Lean: ConLeche.Cached.ctorRightTC_spec  Verify_Cached_DiscC5.lean:898 *)
Theorem CL_Cached_ctorRightTC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       (!(oo:CL_Name option).
          CL_Triple_CheckCM (CL_Cached_ctorRightTI mode (CL_mkFEnv env) eager f d a b oo)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs
                 (CL_Cached_ctorRightTP_FueledM (CL_fueledFns mode eager env) env d mode eager a b oo)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> Cases >>
  simp [CL_Triple_CheckCM_run, CL_Cached_ctorRightTI_def, CL_Cached_ctorRightTP_FueledM_def,
        CL_Cached_ctorTargetForC_eq] >>
  rpt (gen_tac ORELSE disch_tac) >-
    (disc5_step CL_Cached_ctorLeftTC_spec >> simp []) >>
  disc5_st_bind >> disc5_step CL_Cached_SSimC_whnf_spec >> disc5_reduce >>
  disc5_step CL_Cached_ctorRightC_spec >> simp []
QED

(* Lean: ConLeche.Cached.defeqBodyC_spec  Verify_Cached_DiscC5.lean:907 *)
Theorem CL_Cached_defeqBodyC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqBodyI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env d a b) v))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_defeqBodyI_eq, disc5_body_p,
        CL_FEnv_ok_mkFEnv, CL_Cached_ctorTargetForC_eq] >>
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `a = b` >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  disc5_step CL_Cached_ctorRightTC_spec >> simp []
QED
