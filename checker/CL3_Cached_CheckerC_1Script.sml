Theory CL3_Cached_CheckerC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CheckerC CLT3_Cached_StateC
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3TeleS
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT3_Kernel_Error
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.sharedOpsRuleR  Cached_CheckerC.lean:188 *)
Definition CL_Cached_sharedOpsRuleR_def:
  (CL_Cached_sharedOpsRuleR : CL_CheckMode -> CL_FEnv -> CL_CheckerOps) (mode:CL_CheckMode) (fe:CL_FEnv) =
    let xsrc = CL_Cached_sharedOpsC mode fe in
    <| inferType := (\(x:CL_Env) (d:num) (e:CL_Expr).
                     CL_StateT_bind CL_Cached_flushC (\(xr:unit).
                     CL_StateT_bind (CL_Cached_opI mode fe d e) (\(t:CL_Expr).
                     CL_StateT_bind CL_Cached_flushC (\(xr1:unit). CL_StateT_pure t)))) ;
       isDefEq := xsrc.isDefEq ;
       ensureSort := xsrc.ensureSort ;
       whnf := xsrc.whnf |>
End
