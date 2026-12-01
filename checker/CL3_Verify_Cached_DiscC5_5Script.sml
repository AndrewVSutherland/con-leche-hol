Theory CL3_Verify_Cached_DiscC5_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC CL_Kernel_ExprOps_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3
  CL3_Verify_Cached_DiscC5_4 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1
  CL3_Kernel_TypeChecker_1 CL_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.bindersLeafP *)
Definition CL_Cached_bindersLeafP_PairM_def:
  (CL_Cached_bindersLeafP_PairM : CL_CoreFns_PairM -> CL_CheckMode -> bool -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (mode:CL_CheckMode)
    (lam:bool)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_defeqBindersInner_PairM mode r lam d (CL_Expr_instantiateList b1 fvs 0)
      (CL_Expr_instantiateList b2 fvs 0)
End

(* Aux: added instances of ConLeche.Cached.bindersStepP *)
Definition CL_Cached_bindersStepP_PairM_def:
  (CL_Cached_bindersStepP_PairM : CL_CoreFns_PairM -> CL_CheckMode -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (mode:CL_CheckMode)
    (lam:bool)
    (n:num)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    case CL_Expr_binderPairQ lam b1 b2 of
      SOME (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) =>
          CL_defeqBinders_PairM mode r lam n (d + 1) fvs (FST q) (FST (SND q)) (FST (SND (SND q)))
            (SND (SND (SND q)))
    | NONE => CL_Cached_bindersLeafP_PairM r mode lam d fvs b1 b2
End

(* Aux: added instances of ConLeche.Cached.defeqBinders_zero *)
Theorem CL_Cached_defeqBinders_zero_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_defeqBinders_FueledM mode r lam 0 d fvs ty1 body1 ty2 body2 =
         CL_FueledM_bind (CL_defeqDomain_FueledM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0))
           (\(r1:bool).
              if r1 then
                CL_Cached_bindersLeafP_FueledM r mode lam d
                  (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
                  body1
                  body2
              else
                CL_FueledM_pure F))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [Once CL_defeqBinders_FueledM_def, GSYM ADD1,
        CL_Cached_bindersLeafP_FueledM_def]
QED

Theorem CL_Cached_defeqBinders_zero_PairM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_defeqBinders_PairM mode r lam 0 d fvs ty1 body1 ty2 body2 =
         CL_PairM_bind (CL_defeqDomain_PairM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0))
           (\(r1:bool).
              if r1 then
                CL_Cached_bindersLeafP_PairM r mode lam d
                  (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
                  body1
                  body2
              else
                CL_PairM_pure F))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [Once CL_defeqBinders_PairM_def, GSYM ADD1,
        CL_Cached_bindersLeafP_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.defeqBinders_succ *)
Theorem CL_Cached_defeqBinders_succ_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(lam:bool) (n:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_defeqBinders_FueledM mode r lam (n + 1) d fvs ty1 body1 ty2 body2 =
         CL_FueledM_bind (CL_defeqDomain_FueledM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0))
           (\(r1:bool).
              if r1 then
                CL_Cached_bindersStepP_FueledM r mode lam n d
                  (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
                  body1
                  body2
              else
                CL_FueledM_pure F))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [Once CL_defeqBinders_FueledM_def, GSYM ADD1,
        CL_Cached_bindersLeafP_FueledM_def, CL_Cached_bindersStepP_FueledM_def] >>
  Cases_on `CL_Expr_binderPairQ lam body1 body2` >> simp [] >>
  PairCases_on `x` >> simp []
QED

Theorem CL_Cached_defeqBinders_succ_PairM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(lam:bool) (n:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_defeqBinders_PairM mode r lam (n + 1) d fvs ty1 body1 ty2 body2 =
         CL_PairM_bind (CL_defeqDomain_PairM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0))
           (\(r1:bool).
              if r1 then
                CL_Cached_bindersStepP_PairM r mode lam n d
                  (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
                  body1
                  body2
              else
                CL_PairM_pure F))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [Once CL_defeqBinders_PairM_def, GSYM ADD1,
        CL_Cached_bindersLeafP_PairM_def, CL_Cached_bindersStepP_PairM_def] >>
  Cases_on `CL_Expr_binderPairQ lam body1 body2` >> simp [] >>
  PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.Cached.BindersSpec  Verify_Cached_DiscC5.lean:268 *)
Definition CL_Cached_BindersSpec_def:
  (CL_Cached_BindersSpec : CL_CheckMode -> bool -> CL_Env -> num -> num -> bool) (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (f:num)
    (n:num) <=>
    !(lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr) (s0:CL_Cached_CState).
      CL_Cached_CSOK mode eager env s0 ==>
      CL_Expr_WScoped d (CL_Expr_instantiateList ty1 (REVERSE fvs) 0) ==>
      CL_Expr_WScoped d (CL_Expr_instantiateList body1 (REVERSE fvs) 1) ==>
      CL_Expr_WScoped d (CL_Expr_instantiateList ty2 (REVERSE fvs) 0) ==>
      CL_Expr_WScoped d (CL_Expr_instantiateList body2 (REVERSE fvs) 1) ==>
      CL_Triple_CheckCM
        (CL_Cached_defeqBindersI mode (CL_mkFEnv env) eager f lam n d fvs ty1 body1 ty2 body2)
        (\(s:CL_Cached_CState). s = s0)
        (\(v:bool) (s':CL_Cached_CState).
           CL_Cached_CSOK mode eager env s' /\
           CL_Cached_Runs
             (CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam n d (REVERSE fvs) ty1 body1 ty2
                body2)
             v)
End

(* Lean: ConLeche.Cached.BindersSpec.triple  Verify_Cached_DiscC5.lean:285 *)
Theorem CL_Cached_BindersSpec_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (n:num).
    CL_Cached_BindersSpec mode eager env f n ==>
    (!(lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty1 (REVERSE fvs) 0) ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList body1 (REVERSE fvs) 1) ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty2 (REVERSE fvs) 0) ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList body2 (REVERSE fvs) 1) ==>
       CL_Triple_CheckCM
         (CL_Cached_defeqBindersI mode (CL_mkFEnv env) eager f lam n d fvs ty1 body1 ty2 body2)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam n d (REVERSE fvs) ty1 body1 ty2
                 body2)
              v))
Proof
  simp [CL_Cached_BindersSpec_def]
QED

Theorem binders_inst_run:
  CL_Cached_CSOK mode eager env s /\
  CL_Cached_instListRevM e vs k s = CL_Except_ok (r,s') ==>
  CL_Cached_CSOK mode eager env s' /\
  r = CL_Expr_instantiateList e (REVERSE vs) k
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_instListRevM_spec]
QED

(* Lean: ConLeche.Cached.bindersLeafC_spec  Verify_Cached_DiscC5.lean:298 *)
Theorem CL_Cached_bindersLeafC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(lam:bool) (d:num) (fvs:CL_Expr list) (b1:CL_Expr) (b2:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + 1) (CL_Expr_instantiateList b1 (REVERSE fvs) 0) ==>
       CL_Expr_WScoped (d + 1) (CL_Expr_instantiateList b2 (REVERSE fvs) 0) ==>
       CL_Triple_CheckCM (CL_Cached_bindersLeafI mode (CL_mkFEnv env) eager f lam d fvs b1 b2)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_Cached_bindersLeafP_FueledM (CL_fueledFns mode eager env) mode lam d (REVERSE fvs) b1 b2)
              v))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_bindersLeafI_def,
        CL_StateT_bind_ok, CL_Cached_bindersLeafP_FueledM_def] >>
  rpt strip_tac >>
  drule_all binders_inst_run >> strip_tac >> gvs [] >>
  drule_all binders_inst_run >> strip_tac >> gvs [] >>
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_defeqBindersInnerC_spec]
QED

(* Lean: ConLeche.Cached.bindersStepC_spec  Verify_Cached_DiscC5.lean:308 *)
Theorem CL_Cached_bindersStepC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(n:num).
       CL_Cached_BindersSpec mode eager env f n ==>
       (!(lam:bool) (d:num) (fvs:CL_Expr list) (b1:CL_Expr) (b2:CL_Expr) (s0:CL_Cached_CState).
          CL_Cached_CSOK mode eager env s0 ==>
          CL_Expr_WScoped (d + 1) (CL_Expr_instantiateList b1 (REVERSE fvs) 0) ==>
          CL_Expr_WScoped (d + 1) (CL_Expr_instantiateList b2 (REVERSE fvs) 0) ==>
          CL_Triple_CheckCM (CL_Cached_bindersStepI mode (CL_mkFEnv env) eager f lam n d fvs b1 b2)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs
                 (CL_Cached_bindersStepP_FueledM (CL_fueledFns mode eager env) mode lam n d (REVERSE fvs) b1
                    b2)
                 v)))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_binderPairQ lam b1 b2` >>
  simp [CL_Cached_bindersStepI_def, CL_Cached_bindersStepP_FueledM_def] >-
    metis_tac [CL_Cached_bindersLeafC_spec] >>
  `CL_Cached_OptBinderPairWS (d + 1) (REVERSE fvs) (SOME x)` by
    metis_tac [CL_Cached_wscoped_binderPairQ] >>
  fs [CL_Cached_OptBinderPairWS_def] >>
  metis_tac [CL_Cached_BindersSpec_triple]
QED

Theorem binders_defeqE_mono:
  f <= f' /\ (CL_pureFns mode eager env f).defeqE d a b = CL_Except_ok v ==>
  (CL_pureFns mode eager env f').defeqE d a b = CL_Except_ok v
Proof
  strip_tac >> drule (Q.SPECL [`mode`,`eager`,`env`] CL_pureFns_mono) >>
  simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def] >>
  metis_tac []
QED

Theorem binders_fns_ok:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d a b)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
             CL_isDefEqCore_mono, binders_defeqE_mono, CL_inferTypeIO_mono]
QED

Theorem binders_domain_ok:
  CL_FueledM_ok (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d vs a b dom)
Proof
  simp [CL_defeqDomain_FueledM_def] >> IF_CASES_TAC >>
  simp [CL_FueledM_ok_pure, binders_fns_ok]
QED

Theorem binders_leaf_ok:
  CL_FueledM_ok (CL_Cached_bindersLeafP_FueledM (CL_fueledFns mode eager env) mode lam d vs a b)
Proof
  simp [CL_Cached_bindersLeafP_FueledM_def, CL_defeqBindersInner_FueledM_def] >>
  rpt (irule CL_FueledM_ok_bind >> simp [binders_fns_ok] >> gen_tac >>
       rpt COND_CASES_TAC >> simp [CL_FueledM_ok_pure])
QED

Theorem binders_zero_eq:
  !mode eager env. !lam d vs a body1 b body2.
  CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam 0 d vs a body1 b body2 =
  CL_FueledM_bind (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d vs a b (CL_Expr_instantiateList b vs 0))
    (\r. if r then CL_Cached_bindersLeafP_FueledM (CL_fueledFns mode eager env) mode lam d
         (CL_Expr_fvar d (CL_Expr_instantiateList b vs 0)::vs) body1 body2 else CL_FueledM_pure F)
Proof
  rpt gen_tac >> match_mp_tac CL_Cached_defeqBinders_zero_FueledM >> simp [binders_fns_ok]
QED

Theorem binders_succ_eq:
  !mode eager env. !lam n d vs a body1 b body2.
  CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam (n + 1) d vs a body1 b body2 =
  CL_FueledM_bind (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d vs a b (CL_Expr_instantiateList b vs 0))
    (\r. if r then CL_Cached_bindersStepP_FueledM (CL_fueledFns mode eager env) mode lam n d
         (CL_Expr_fvar d (CL_Expr_instantiateList b vs 0)::vs) body1 body2 else CL_FueledM_pure F)
Proof
  rpt gen_tac >> match_mp_tac CL_Cached_defeqBinders_succ_FueledM >> simp [binders_fns_ok]
QED

Theorem binders_comparison_ok:
  !n lam d vs a body1 b body2.
  CL_FueledM_ok (CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam n d vs a body1 b body2)
Proof
  Induct >> rpt gen_tac >>
  simp [Once binders_zero_eq, Once (SIMP_RULE (srw_ss()) [GSYM ADD1] binders_succ_eq)] >>
  irule CL_FueledM_ok_bind >> simp [binders_domain_ok] >>
  Cases >> simp [CL_FueledM_ok_pure, binders_leaf_ok] >>
  simp [CL_Cached_bindersStepP_FueledM_def] >> CASE_TAC >>
  simp [binders_leaf_ok]
QED

Theorem binders_step_ok:
  CL_FueledM_ok (CL_Cached_bindersStepP_FueledM (CL_fueledFns mode eager env) mode lam n d vs a b)
Proof
  simp [CL_Cached_bindersStepP_FueledM_def] >> CASE_TAC >>
  simp [binders_leaf_ok, binders_comparison_ok]
QED

Theorem binders_open_scope:
  CL_Expr_WScoped d dom /\ CL_Expr_WScoped d (CL_Expr_instantiateList body (REVERSE vs) 1) ==>
  CL_Expr_WScoped (d+1) (CL_Expr_instantiateList body (REVERSE (SNOC (CL_Expr_fvar d dom) vs)) 0)
Proof
  simp [REVERSE_SNOC, CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Expr_WScoped_instantiate1]
QED

Theorem binders_domain_run:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d (CL_Expr_instantiateList ty1 (REVERSE vs) 0) /\ CL_Expr_WScoped d dom /\
  CL_Cached_defeqDomainI mode (CL_mkFEnv env) eager f d vs ty1 ty2 dom s = CL_Except_ok (r,s') ==>
  CL_Cached_CSOK mode eager env s' /\
  CL_Cached_Runs (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d (REVERSE vs) ty1 ty2 dom) r
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_defeqDomainC_spec]
QED

Theorem binders_runs_if:
  CL_FueledM_ok x /\ CL_FueledM_ok y /\ CL_Cached_Runs x r /\
  (if r then CL_Cached_Runs y v else v = F) ==>
  CL_Cached_Runs (CL_FueledM_bind x (\a. if a then y else CL_FueledM_pure F)) v
Proof
  strip_tac >> qspec_then `x` mp_tac (INST_TYPE [``:'alpha`` |-> ``:bool``, ``:'beta`` |-> ``:bool``] CL_Cached_Runs_bind) >>
  simp [] >> disch_then (qspec_then `\a. if a then y else CL_FueledM_pure F` mp_tac) >>
  impl_tac >- (Cases >> simp [CL_FueledM_ok_pure]) >>
  disch_then (qspecl_then [`r`,`v`] mp_tac) >>
  Cases_on `r` >> fs [CL_Cached_Runs_pure_eq]
QED

(* Lean: ConLeche.Cached.bindersSpec_all  Verify_Cached_DiscC5.lean:320 *)
Theorem CL_Cached_bindersSpec_all:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==> (!(fuel:num). CL_Cached_BindersSpec mode eager env f fuel)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Cached_BindersSpec_def, CL_Triple_CheckCM_run] >>
  simp [Once (MATCH_MP (Q.SPECL [`mode`,`eager`,`CL_mkFEnv env`]
                 CL_Cached_defeqBindersI_zero) CL_FEnv_ok_mkFEnv),
        Once (SIMP_RULE (srw_ss()) [GSYM ADD1]
           (MATCH_MP (Q.SPECL [`mode`,`eager`,`CL_mkFEnv env`]
                 CL_Cached_defeqBindersI_succ) CL_FEnv_ok_mkFEnv)),
        Once binders_zero_eq, Once (SIMP_RULE (srw_ss()) [GSYM ADD1] binders_succ_eq),
        CL_StateT_bind_pure, CL_StateT_bind_ok] >>
  rpt strip_tac >>
  drule_all binders_inst_run >> strip_tac >> gvs [] >>
  rename1 `CL_Cached_defeqDomainI _ _ _ _ d fvs ty1 ty2 _ _ = CL_Except_ok (cmp,sm)` >>
  drule_all binders_domain_run >> strip_tac >>
  (Cases_on `cmp` >> gvs [CL_StateT_pure_apply] >-
     (`CL_Expr_WScoped (d+1) (CL_Expr_instantiateList body1 (REVERSE (SNOC (CL_Expr_fvar d (CL_Expr_instantiateList ty2 (REVERSE fvs) 0)) fvs)) 0) /\
       CL_Expr_WScoped (d+1) (CL_Expr_instantiateList body2 (REVERSE (SNOC (CL_Expr_fvar d (CL_Expr_instantiateList ty2 (REVERSE fvs) 0)) fvs)) 0)` by
        metis_tac [binders_open_scope] >>
      FIRST [drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_bindersLeafC_spec),
             drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_bindersStepC_spec)] >>
      simp [REVERSE_SNOC] >> strip_tac >> simp [] >>
      irule binders_runs_if >> simp [binders_domain_ok, binders_leaf_ok, binders_step_ok] >>
      qexists_tac `T` >> simp []) >>
   irule binders_runs_if >> simp [binders_domain_ok, binders_leaf_ok, binders_step_ok] >>
   qexists_tac `F` >> simp [])
QED

(* Lean: ConLeche.Cached.defeqBindersC_spec  Verify_Cached_DiscC5.lean:335 *)
Theorem CL_Cached_defeqBindersC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(fuel:num) (lam:bool) (d:num) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty1 ==>
       CL_Expr_WScoped d body1 ==>
       CL_Expr_WScoped d ty2 ==>
       CL_Expr_WScoped d body2 ==>
       CL_Triple_CheckCM
         (CL_Cached_defeqBindersI mode (CL_mkFEnv env) eager f lam fuel d [] ty1 body1 ty2 body2)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam fuel d [] ty1 body1 ty2 body2)
              v))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  drule CL_Cached_bindersSpec_all >> disch_then (qspec_then `fuel` mp_tac) >>
  simp [CL_Cached_BindersSpec_def] >>
  disch_then (qspecl_then [`lam`,`d`,`[]`,`ty1`,`body1`,`ty2`,`body2`,`s0`] mp_tac) >>
  simp [CL_Expr_instantiateList_nil]
QED
