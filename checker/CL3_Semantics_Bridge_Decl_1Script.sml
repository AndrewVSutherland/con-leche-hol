Theory CL3_Semantics_Bridge_Decl_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Checker CLT3_Kernel_Basis
  CL3_Semantics_Decl_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Checker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.natEqsRun_of_certs  Semantics_Bridge_Decl.lean:27 *)
Theorem CL_Semantics_natEqsRun_of_certs:
  !(FF:num) (env:CL_Env) (eqs:(CL_Expr # CL_Expr) list).
    CL_certifyNatEqs_CheckM (CL_fueledOps CL_CheckMode_verified FF) env eqs = CL_Except_ok T ==>
    CL_Semantics_NatEqsRun FF env eqs
Proof
  gen_tac >> gen_tac >> Induct_on `eqs` >-
    simp [CL_Semantics_NatEqsRun_def] >>
  gen_tac >>
  Cases_on `CL_isDefEqCore CL_CheckMode_verified F env FF 2 (FST h) (SND h)` >>
  fs [CL_certifyNatEqs_CheckM_def, CL_fueledOps_def, CL_Except_bind_simps] >>
  rename1 `CL_Except_ok b` >> Cases_on `b` >>
  fs [CL_Semantics_NatEqsRun_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.declQuotRunOf  Semantics_Bridge_Decl.lean:63 *)
Theorem CL_Semantics_declQuotRunOf:
  !(env:CL_Env) (env2:CL_Env) (k:CL_QuotKind) (cv:CL_ConstantVal).
    CL_checkQuotRecord_CheckM env k cv = CL_Except_ok env2 ==> CL_Semantics_DeclQuotRun env k cv env2
Proof
  rpt gen_tac >>
  Cases_on `CL_quotPinHit k cv` >>
  Cases_on `CL_quotPredsOk (CL_Env_findQ env) k` >>
  fs [CL_checkQuotRecord_CheckM_def, CL_Except_bind_simps, CL_Semantics_DeclQuotRun_def] >>
  Cases_on `IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name (CL_quotAt k cv)))` >>
  fs [CL_installBasisDecl_CheckM_def, CL_Except_bind_simps]
QED
