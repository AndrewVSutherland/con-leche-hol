Theory CL3_Verify_Cached_Grind_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_StateC CLT3_Kernel_Core CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.SimC.triple  Verify_Cached_Grind.lean:167 *)
Theorem CL_Cached_SimC_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (P:'beta -> 'beta -> bool) (WW:'beta -> bool) (s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'beta) CL_Except).
    CL_FueledM_ok p ==>
    (!(v':'beta) (v:'beta). P v' v ==> v' = v /\ WW v') ==>
    CL_Cached_SimC mode eager env s0 P c p ==>
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0)
      (\(v:'beta) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v /\ WW v)
Proof
  simp [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.of_triple  Verify_Cached_Grind.lean:178 *)
Theorem CL_Cached_SimC_of_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (P:'beta -> 'beta -> bool) (WW:'beta -> bool) (s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'beta) CL_Except).
    CL_FueledM_ok p ==>
    (!(v:'beta). WW v ==> P v v) ==>
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0)
      (\(v:'beta) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v /\ WW v) ==>
    CL_Cached_SimC mode eager env s0 P c p
Proof
  simp [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.tripleVC  Verify_Cached_Grind.lean:188 *)
Theorem CL_Cached_SimC_tripleVC:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'beta) CL_Except).
    CL_FueledM_ok p ==>
    CL_Cached_SimC mode eager env s0 CL_Cached_RelVC c p ==>
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0)
      (\(v:'beta) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v)
Proof
  simp [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def,
        CL_Cached_RelVC_def]
QED

(* Lean: ConLeche.Cached.SimC.of_tripleVC  Verify_Cached_Grind.lean:197 *)
Theorem CL_Cached_SimC_of_tripleVC:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'beta) CL_Except).
    CL_FueledM_ok p ==>
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0)
      (\(v:'beta) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v) ==>
    CL_Cached_SimC mode eager env s0 CL_Cached_RelVC c p
Proof
  simp [CL_Cached_SimC_def, CL_Triple_CheckCM_run, CL_Cached_Runs_def,
        CL_Cached_RelVC_def]
QED

(* Lean: ConLeche.Cached.CEff.triple  Verify_Cached_Grind.lean:205 *)
Theorem CL_Cached_CEff_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (Q:'beta -> bool) (s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except).
    CL_Cached_CEff mode eager env s0 Q c ==>
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0)
      (\(v:'beta) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ Q v)
Proof
  simp [CL_Cached_CEff_def, CL_Triple_CheckCM_run]
QED

(* Lean: ConLeche.Cached.liftFueled_spec  Verify_Cached_Grind.lean:210 *)
Theorem CL_Cached_liftFueled_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(what:CL_String) (oo:'alpha option).
       CL_Triple_CheckCM (CL_liftFueled what oo) (\(s:CL_Cached_CState). s = s0)
         (\(a:'alpha) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (CL_liftFueled_FueledM what oo) a))
Proof
  rpt strip_tac >>
  irule CL_Cached_SimC_tripleVC >>
  Cases_on `oo` >>
  simp [CL_Cached_SimC_def, CL_Cached_RelVC_def, CL_liftFueled_def,
        CL_StateT_pure_apply, CL_StateT_throw_apply, CL_liftFueled_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_ok_def]
QED
