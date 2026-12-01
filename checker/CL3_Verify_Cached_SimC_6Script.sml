Theory CL3_Verify_Cached_SimC_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_StateC CLT3_Kernel_Core
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.RelEC  Verify_Cached_SimC.lean:414 *)
Definition CL_Cached_RelEC_def:
  (CL_Cached_RelEC : num -> CL_Expr -> CL_Expr -> bool) (d:num) (v':CL_Expr) (v:CL_Expr) <=>
    CL_Cached_RelC v' v /\ CL_Expr_WScoped d v
End

(* Lean: ConLeche.Cached.RelVC  Verify_Cached_SimC.lean:420 *)
Definition CL_Cached_RelVC_def:
  (CL_Cached_RelVC : 'alpha -> 'alpha -> bool) (b:'alpha) (a:'alpha) <=> b = a
End

(* Lean: ConLeche.Cached.SimC.pure  Verify_Cached_SimC.lean:427 *)
Theorem CL_Cached_SimC_pure:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (b:'beta) (a:'alpha).
    CL_Cached_CSOK mode eager env s0 ==>
    P b a ==>
    CL_Cached_SimC mode eager env s0 P (CL_StateT_pure b) (CL_FueledM_pure a)
Proof
  simp [CL_Cached_SimC_def, CL_StateT_pure_apply, CL_FueledM_pure_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.throw  Verify_Cached_SimC.lean:435 *)
Theorem CL_Cached_SimC_throw:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (e:CL_CheckError) (p:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok p ==> CL_Cached_SimC mode eager env s0 P (CL_StateT_throw e) p
Proof
  simp [CL_Cached_SimC_def, CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.SimC.wp  Verify_Cached_SimC.lean:441 *)
Theorem CL_Cached_SimC_wp:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (Q:'beta -> 'alpha -> bool) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok p ==>
    CL_Cached_SimC mode eager env s0 P c p ==>
    (!(v':'beta) (v:'alpha). P v' v ==> (?(FF:num). p FF = CL_Except_ok v) ==> Q v' v) ==>
    CL_Cached_SimC mode eager env s0 Q c p
Proof
  rw [CL_Cached_SimC_def] >> res_tac >> metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.wr  Verify_Cached_SimC.lean:451 *)
Theorem CL_Cached_SimC_wr:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok p ==>
    (!(q:num -> (CL_CheckError, 'alpha) CL_Except).
       CL_FueledM_ok q ==>
       CL_Cached_SimC mode eager env s0 P c p ==>
       (!(v:'alpha) (FF:num). p FF = CL_Except_ok v ==> (?(F':num). q F' = CL_Except_ok v)) ==>
       CL_Cached_SimC mode eager env s0 P c q)
Proof
  rw [CL_Cached_SimC_def] >> res_tac >> metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.liftFueled  Verify_Cached_SimC.lean:463 *)
Theorem CL_Cached_SimC_liftFueled:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (what:CL_String) (oo:'alpha option).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Cached_SimC mode eager env s0 CL_Cached_RelVC (CL_liftFueled what oo) (CL_liftFueled_FueledM what oo)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `oo` >>
  simp [CL_liftFueled_def, CL_liftFueled_FueledM_def] >-
    simp [CL_Cached_SimC_throw, CL_FueledM_ok_throw] >>
  irule CL_Cached_SimC_pure >> simp [CL_Cached_RelVC_def]
QED

(* Lean: ConLeche.Cached.CEff.pure  Verify_Cached_SimC.lean:476 *)
Theorem CL_Cached_CEff_pure:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (Q:'beta -> bool) (b:'beta).
    CL_Cached_CSOK mode eager env s0 ==> Q b ==> CL_Cached_CEff mode eager env s0 Q (CL_StateT_pure b)
Proof
  simp [CL_Cached_CEff_def, CL_StateT_pure_apply]
QED
