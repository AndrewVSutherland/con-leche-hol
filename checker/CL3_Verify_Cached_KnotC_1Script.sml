Theory CL3_Verify_Cached_KnotC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_Env
  CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.whnfCoreI_spec  Verify_Cached_KnotC.lean:47 *)
Theorem CL_Cached_whnfCoreI_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    (!(c:bool).
       CL_Cached_BodySpec mode eager env (CL_Cached_whnfCoreBodyI mode (CL_mkFEnv env) eager f c)
         (\(d:num) (i:CL_Expr). (CL_fueledFns mode eager env).whnfCore c d i)) ==>
    (!(c:bool) (s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_whnfCoreI mode (CL_mkFEnv env) eager (f + 1) c d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d i) r /\
            CL_Expr_WScoped d r))
Proof
  simp [GSYM ADD1, Once CL_Cached_whnfCoreI_def, CL_Cached_BodySpec_def]
QED
