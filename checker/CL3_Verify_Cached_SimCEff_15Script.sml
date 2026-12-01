Theory CL3_Verify_Cached_SimCEff_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_StateC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Expr CLT_Kernel_Level CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_EnvBound_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.constValAtM_spec  Verify_Cached_SimCEff.lean:429 *)
Theorem CL_Cached_constValAtM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(nI:CL_Name) (n:CL_Name) (us:CL_Level list).
       CL_Triple_CheckCM (CL_Cached_constValAtM (CL_mkFEnv env) nI n us) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_constValAtQ env n us = SOME r))
Proof
  simp [CL_Triple_CheckCM_run] >>
  rpt (gen_tac ORELSE disch_tac) >>
  sg ‘?cv v hint. CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint)’
  >- (Cases_on ‘FLOOKUP s0.constValAt (n, us)’
      >- (Cases_on ‘CL_Env_findQ env n’ >> fs []
          >- fs [CL_Cached_constValAtM_def, Once CL_StateT_bind_apply,
                 CL_StateT_modifyGet_apply, CL_mkFEnv_findQ, CL_StateT_throw_apply] >>
          Cases_on ‘x’ >>
          fs [CL_Cached_constValAtM_def, Once CL_StateT_bind_apply,
              CL_StateT_modifyGet_apply, CL_mkFEnv_findQ, CL_StateT_throw_apply]) >>
      qpat_x_assum ‘CL_Cached_CSOK mode eager env s0’
        (mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [CL_Cached_CSOK_def]) >>
      disch_then (qspecl_then [‘n’, ‘us’, ‘x’] mp_tac) >> simp [] >>
      strip_tac >> metis_tac []) >>
  mp_tac (Q.SPECL [‘mode’, ‘eager’, ‘env’, ‘s0’] CL_Cached_constValAtM_spec_of_find) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  disch_then (qspecl_then [‘nI’, ‘n’, ‘us’, ‘cv’, ‘v’, ‘hint’] mp_tac) >>
  fs [CL_Triple_CheckCM_run, CL_Cached_constValAtQ_def] >>
  disch_then drule >> simp []
QED
