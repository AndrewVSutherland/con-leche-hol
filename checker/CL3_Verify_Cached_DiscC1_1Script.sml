Theory CL3_Verify_Cached_DiscC1_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift
  CLT3_Cached_StateC CLT3_Kernel_Error CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Core_1 CL3_Kernel_Core_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.SSimC  Verify_Cached_DiscC1.lean:38 *)
Definition CL_Cached_SSimC_def:
  CL_Cached_SSimC (mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) <=>
    (!(c:bool) (s0:CL_Cached_CState) (d:num) (i:CL_Expr) (e:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i e ==>
       CL_Expr_WScoped d e ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_whnfCoreI mode (CL_mkFEnv env) eager f c d i)
         ((CL_fueledFns mode eager env).whnfCore c d e)) /\
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (e:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i e ==>
       CL_Expr_WScoped d e ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_whnfI mode (CL_mkFEnv env) eager f d i)
         ((CL_fueledFns mode eager env).whnf d e)) /\
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (e:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i e ==>
       CL_Expr_WScoped d e ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_inferI mode (CL_mkFEnv env) eager f F d i)
         ((CL_fueledFns mode eager env).infer d e)) /\
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (j:CL_Expr) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i a ==>
       CL_Cached_RelC j b ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Cached_SimC mode eager env s0 CL_Cached_RelVC
         (CL_Cached_defeqI mode (CL_mkFEnv env) eager f d i j)
         ((CL_fueledFns mode eager env).defeq d a b)) /\
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (j:CL_Expr) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i a ==>
       CL_Cached_RelC j b ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Cached_SimC mode eager env s0 CL_Cached_RelVC
         (CL_Cached_defeqEI mode (CL_mkFEnv env) eager f d i j)
         ((CL_fueledFns mode eager env).defeqE d a b)) /\
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr) (e:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC i e ==>
       CL_Expr_WScoped d e ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_inferI mode (CL_mkFEnv env) eager f T d i)
         ((CL_fueledFns mode eager env).inferIO d e))
End

(* Lean: ConLeche.Cached.ssimC_zero  Verify_Cached_DiscC1.lean:80 *)
Theorem CL_Cached_ssimC_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Cached_SSimC mode eager env 0
Proof
  rw [CL_Cached_SSimC_def, CL_Cached_SimC_def] >>
  fs [Once CL_Cached_whnfCoreI_def, Once CL_Cached_whnfI_def,
        Once CL_Cached_inferI_def, Once CL_Cached_defeqI_def,
        Once CL_Cached_defeqEI_def, CL_StateT_throw_apply]
QED
