Theory CL3_Verify_Cached_Grind_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.BodySpec  Verify_Cached_Grind.lean:499 *)
Definition CL_Cached_BodySpec_def:
  (CL_Cached_BodySpec : CL_CheckMode -> bool -> CL_Env -> (num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) -> (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (body:num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (spec:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) <=>
    !(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
      CL_Cached_CSOK mode eager env s0 ==>
      CL_Expr_WScoped d i ==>
      CL_Triple_CheckCM (body d i) (\(s:CL_Cached_CState). s = s0)
        (\(r:CL_Expr) (s':CL_Cached_CState).
           CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (spec d i) r /\ CL_Expr_WScoped d r)
End

(* Lean: ConLeche.Cached.BodySpec.triple  Verify_Cached_Grind.lean:508 *)
Theorem CL_Cached_BodySpec_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (body:num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) (spec:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (spec a0 a1)) ==>
    CL_Cached_BodySpec mode eager env body spec ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (body d i) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (spec d i) r /\ CL_Expr_WScoped d r))
Proof
  simp [CL_Cached_BodySpec_def]
QED

(* Lean: ConLeche.Cached.BodySpecB  Verify_Cached_Grind.lean:514 *)
Definition CL_Cached_BodySpecB_def:
  (CL_Cached_BodySpecB : CL_CheckMode -> bool -> CL_Env -> (num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) -> (num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (body:num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (spec:num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) <=>
    !(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr).
      CL_Cached_CSOK mode eager env s0 ==>
      CL_Expr_WScoped d a ==>
      CL_Expr_WScoped d b ==>
      CL_Triple_CheckCM (body d a b) (\(s:CL_Cached_CState). s = s0)
        (\(r:bool) (s':CL_Cached_CState). CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (spec d a b) r)
End

(* Lean: ConLeche.Cached.BodySpecB.triple  Verify_Cached_Grind.lean:523 *)
Theorem CL_Cached_BodySpecB_triple:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (body:num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) (spec:num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except).
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (spec a0 a1 a2)) ==>
    CL_Cached_BodySpecB mode eager env body spec ==>
    (!(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (body d a b) (\(s:CL_Cached_CState). s = s0)
         (\(r:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (spec d a b) r))
Proof
  simp [CL_Cached_BodySpecB_def]
QED
