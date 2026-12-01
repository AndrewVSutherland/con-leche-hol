Theory CL3_Verify_Cached_DiscC1_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_CoreC
  CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC1_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem simEC_spec[local]:
  CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d) c p ==>
  CL_Triple_CheckCM c (\s. s = s0)
    (\v s'. CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v /\ CL_Expr_WScoped d v)
Proof
  rw [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def] >>
  res_tac >> imp_res_tac CL_Cached_relEC_inv >> metis_tac []
QED

Theorem simVC_spec[local]:
  CL_Cached_SimC mode eager env s0 CL_Cached_RelVC c p ==>
  CL_Triple_CheckCM c (\s. s = s0)
    (\v s'. CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v)
Proof
  rw [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def,
      CL_Cached_RelVC_def] >> res_tac >> metis_tac []
QED

fun ssim_spec lemma n args =
  rpt strip_tac >> irule lemma >>
  qpat_x_assum `CL_Cached_SSimC _ _ _ _`
    (mp_tac o Q.SPECL args o (fn th => List.nth (CONJUNCTS th,n)) o
      REWRITE_RULE [CL_Cached_SSimC_def]) >>
  simp [CL_Cached_RelC_refl] >> metis_tac [];

(* Lean: ConLeche.Cached.SSimC.whnfCore_spec  Verify_Cached_DiscC1.lean:100 *)
Theorem CL_Cached_SSimC_whnfCore_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(c:bool) (s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_whnfCoreI mode (CL_mkFEnv env) eager f c d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d i) r /\
            CL_Expr_WScoped d r))
Proof
  ssim_spec simEC_spec 0 [`c`,`s0`,`d`,`i`,`i`]
QED

(* Lean: ConLeche.Cached.SSimC.whnf_spec  Verify_Cached_DiscC1.lean:107 *)
Theorem CL_Cached_SSimC_whnf_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_whnfI mode (CL_mkFEnv env) eager f d i) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r /\
            CL_Expr_WScoped d r))
Proof
  ssim_spec simEC_spec 1 [`s0`,`d`,`i`,`i`]
QED

(* Lean: ConLeche.Cached.SSimC.infer_spec  Verify_Cached_DiscC1.lean:114 *)
Theorem CL_Cached_SSimC_infer_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_inferI mode (CL_mkFEnv env) eager f F d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).infer d i) r /\
            CL_Expr_WScoped d r))
Proof
  ssim_spec simEC_spec 2 [`s0`,`d`,`i`,`i`]
QED

(* Lean: ConLeche.Cached.SSimC.inferIO_spec  Verify_Cached_DiscC1.lean:121 *)
Theorem CL_Cached_SSimC_inferIO_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_inferI mode (CL_mkFEnv env) eager f T d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d i) r /\
            CL_Expr_WScoped d r))
Proof
  ssim_spec simEC_spec 5 [`s0`,`d`,`i`,`i`]
QED

(* Lean: ConLeche.Cached.SSimC.defeq_spec  Verify_Cached_DiscC1.lean:128 *)
Theorem CL_Cached_SSimC_defeq_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (j:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d j ==>
       CL_Triple_CheckCM (CL_Cached_defeqI mode (CL_mkFEnv env) eager f d i j)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d i j) r))
Proof
  ssim_spec simVC_spec 3 [`s0`,`d`,`i`,`j`,`i`,`j`]
QED

(* Lean: ConLeche.Cached.SSimC.defeqE_spec  Verify_Cached_DiscC1.lean:134 *)
Theorem CL_Cached_SSimC_defeqE_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (j:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d j ==>
       CL_Triple_CheckCM (CL_Cached_defeqEI mode (CL_mkFEnv env) eager f d i j)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).defeqE d i j) r))
Proof
  ssim_spec simVC_spec 4 [`s0`,`d`,`i`,`j`,`i`,`j`]
QED
