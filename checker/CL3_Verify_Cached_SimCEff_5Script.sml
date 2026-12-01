Theory CL3_Verify_Cached_SimCEff_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Level
  CLT3_Kernel_Error CLT3_Cached_StateC CLT3_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Expr CLT_Kernel_Env
  CL_Kernel_Expr_1 CL3_Verify_Level_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isEquivLM_spec  Verify_Cached_SimCEff.lean:225 *)
Theorem CL_Cached_isEquivLM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(l:CL_Level) (r:CL_Level).
       CL_Triple_CheckCM (CL_Cached_isEquivLM l r) (\(s:CL_Cached_CState). s = s0)
         (\(ob:bool option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ ob = CL_Level_isEquiv l r))
Proof
  simp [CL_Triple_CheckCM_def] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `l = r`
  >- (gvs [CL_Cached_isEquivLM_def, CL_StateT_pure_apply, CL_Level_isEquiv_of_beq]) >>
  drule CL_Cached_CSOK_lsimpOK >> strip_tac >>
  Cases_on `FLOOKUP s0.eqvC (l,r)`
  >- (
    qspecl_then [`l`, `r`] assume_tac CL_Cached_isEquiv_cascade_eq >>
    drule CL_Cached_LsimpOK_simplifyMemo_fst >> disch_then (qspec_then `l` assume_tac) >>
    drule CL_Cached_LsimpOK_simplifyMemo_snd >> disch_then (qspec_then `l` assume_tac) >>
    `FST (CL_Cached_simplifyMemo (SND (CL_Cached_simplifyMemo s0.lsimpC l)) r) = CL_Level_simplify r` by
      metis_tac [CL_Cached_LsimpOK_simplifyMemo_fst] >>
    `CL_Cached_LsimpOK (SND (CL_Cached_simplifyMemo (SND (CL_Cached_simplifyMemo s0.lsimpC l)) r))` by
      metis_tac [CL_Cached_LsimpOK_simplifyMemo_snd] >>
    fs [CL_Cached_isEquivLM_def, CL_StateT_modifyGet_apply, GSYM CL_Cached_simplifyMemo_def] >>
    Cases_on `CL_Cached_simplifyMemo s0.lsimpC l` >>
    rename1 `CL_Cached_simplifyMemo s0.lsimpC l = (_,mp1)` >> gvs [] >>
    Cases_on `CL_Cached_simplifyMemo mp1 r` >> gvs [] >>
    Cases_on `CL_Level_simplify l = CL_Level_simplify r` >> gvs [] >>
    TRY (Cases_on `CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify l) (CL_Level_simplify r) 0` >> gvs []) >>
    TRY (Cases_on `x:bool` >> gvs []) >>
    TRY (Cases_on `CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify r) (CL_Level_simplify l) 0` >> gvs []) >>
    metis_tac [CL_Cached_CSOK_withLsimp, CL_Cached_CSOK_withLsimpEqv]) >>
  gvs [CL_Cached_isEquivLM_def, CL_StateT_modifyGet_apply] >>
  metis_tac [CL_Cached_CSOK_eqv_hit, optionTheory.NOT_NONE_SOME]
QED
