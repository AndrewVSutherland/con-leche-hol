Theory CL3_Semantics_Decl_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT3_Kernel_Error
  CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.NatEqsRun  Semantics_Decl.lean:26 *)
Definition CL_Semantics_NatEqsRun_def:
  (CL_Semantics_NatEqsRun : num -> CL_Env -> (CL_Expr # CL_Expr) list -> bool) (FF:num) (env:CL_Env)
    (eqs:(CL_Expr # CL_Expr) list) <=>
    !(eq:CL_Expr # CL_Expr).
      MEM eq eqs ==> CL_isDefEqCore CL_CheckMode_verified F env FF 2 (FST eq) (SND eq) = CL_Except_ok T
End

(* Lean: ConLeche.Semantics.BasisInstallRun  Semantics_Decl.lean:37 *)
Definition CL_Semantics_BasisInstallRun_def:
  ((CL_Semantics_BasisInstallRun : CL_Env -> CL_ConstantInfo list -> CL_Env -> bool) (env:CL_Env) []
     (env2:CL_Env) <=>
     env2 = env) /\
  ((CL_Semantics_BasisInstallRun : CL_Env -> CL_ConstantInfo list -> CL_Env -> bool) (env:CL_Env)
     ((ci:CL_ConstantInfo) :: (rest:CL_ConstantInfo list))
     (env2:CL_Env) <=>
     IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name ci)) /\
     CL_Semantics_BasisInstallRun <| consts := (ci :: env.consts) ; tables := env.tables |> rest env2)
End

(* Lean: ConLeche.Semantics.DeclQuotRun  Semantics_Decl.lean:45 *)
Definition CL_Semantics_DeclQuotRun_def:
  (CL_Semantics_DeclQuotRun : CL_Env -> CL_QuotKind -> CL_ConstantVal -> CL_Env -> bool) (env:CL_Env)
    (k:CL_QuotKind)
    (cv:CL_ConstantVal)
    (env2:CL_Env) <=>
    CL_quotPinHit k cv /\
    CL_quotPredsOk (CL_Env_findQ env) k /\
    IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name (CL_quotAt k cv))) /\
    env2 = <| consts := (CL_quotAt k cv :: env.consts) ; tables := env.tables |>
End
