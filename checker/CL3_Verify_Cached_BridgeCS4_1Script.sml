Theory CL3_Verify_Cached_BridgeCS4_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.bindC_ok  Verify_Cached_BridgeCS4.lean:36 *)
Theorem CL_Cached_bindC_ok:
  !(x:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (k:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (s0:CL_Cached_CState) (v:'beta) (s':CL_Cached_CState).
    CL_StateT_bind x k s0 = CL_Except_ok (v, s') ==>
    (?(a:'alpha) (s1:CL_Cached_CState). x s0 = CL_Except_ok (a, s1) /\ k a s1 = CL_Except_ok (v, s'))
Proof
  simp [CL_StateT_bind_ok]
QED

(* Lean: ConLeche.Cached.pureC_ok  Verify_Cached_BridgeCS4.lean:49 *)
Theorem CL_Cached_pureC_ok:
  !(a:'alpha) (s0:CL_Cached_CState) (v:'alpha) (s':CL_Cached_CState).
    CL_StateT_pure a s0 = CL_Except_ok (v, s') ==> a = v /\ s0 = s'
Proof
  simp [CL_StateT_pure_apply]
QED

(* Lean: ConLeche.Cached.FueledM.up  Verify_Cached_BridgeCS4.lean:55 *)
Theorem CL_Cached_FueledM_up:
  !(x:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok x ==>
    (!(FF:num) (F':num) (v:'alpha). FF <= F' ==> x FF = CL_Except_ok v ==> x F' = CL_Except_ok v)
Proof
  simp [CL_FueledM_ok_def, AND_IMP_INTRO]
QED

(* Lean: ConLeche.Cached.throwC_bind_ok  Verify_Cached_BridgeCS4.lean:62 *)
Theorem CL_Cached_throwC_bind_ok:
  !(e:CL_CheckError) (k:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (s0:CL_Cached_CState) (v:'beta) (s':CL_Cached_CState).
    CL_StateT_bind (CL_StateT_throw e) k s0 = CL_Except_ok (v, s') ==> F
Proof
  simp [CL_StateT_bind_ok, CL_StateT_throw_apply]
QED
