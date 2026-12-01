Theory CL3_Verify_CheckerF_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_DeclCheck CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_NatOpPinSet
  CLT3_Kernel_Checker CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT3_Kernel_CoreDefs
  CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT3_Kernel_Error CLT3_Kernel_Name
  CLT3_Kernel_CheckerBase CL3_Verify_EnvBound_1 CL3_Kernel_Checker_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_TrustAxioms_1 CL3_Kernel_FEnv_1 CL3_Verify_CheckerF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.typePinStoredF_eq  Verify_CheckerF.lean:112 *)
Theorem CL_typePinStoredF_eq:
  !(env:CL_Env) (n:CL_Name). CL_typePinStoredF (CL_mkFEnv env) n = CL_typePinStored env n
Proof
  simp [CL_typePinStoredF_def, CL_typePinStored_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.divModPinGuardF_eq  Verify_CheckerF.lean:117 *)
Theorem CL_divModPinGuardF_eq:
  !(ps:CL_NatOpPinSet) (env:CL_Env) (c:CL_Name).
    CL_divModPinGuardF ps (CL_mkFEnv env) c <=> CL_divModPinGuard ps env c
Proof
  simp [CL_divModPinGuardF_def, CL_divModPinGuard_def, CL_constsResolveF_eq,
        CL_mkFEnv_findQ, CL_typePinStoredF_eq]
QED

(* Lean: ConLeche.divModCertsGuardF_eq  Verify_CheckerF.lean:122 *)
Theorem CL_divModCertsGuardF_eq:
  !(ps:CL_NatOpPinSet) (env:CL_Env) (c:CL_Name) (annVal:CL_Expr).
    CL_divModCertsGuardF ps (CL_mkFEnv env) c annVal <=> CL_divModCertsGuard ps env c annVal
Proof
  simp [CL_divModCertsGuardF_def, CL_divModCertsGuard_def, CL_divModCertGuardF_eq]
QED

(* Lean: ConLeche.checkConstantValF_eq  Verify_CheckerF.lean:134 *)
Theorem CL_checkConstantValF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantValF_CheckCM ops (CL_mkFEnv env) cv a b c = CL_checkConstantVal_CheckCM ops env cv a b c
Proof
  PURE_REWRITE_TAC [CL_checkConstantValF_CheckCM_def, CL_checkConstantVal_CheckCM_def,
        CL_mkFEnv_findQ, CL_constsResolveF_eq, CL_mkFEnv_strLit, CL_mkFEnv_env] >>
  rpt gen_tac >> REFL_TAC
QED

(* Lean: ConLeche.checkDivModCertsF_eq  Verify_CheckerF.lean:141 *)
Theorem CL_checkDivModCertsF_eq_CheckM:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (c:CL_Name) (annVal:CL_Expr) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
    CL_checkDivModCertsF_CheckM ops (CL_mkFEnv env) c annVal stmts proofs =
      CL_checkDivModCerts_CheckM ops env c annVal stmts proofs
Proof
  rpt gen_tac >> qid_spec_tac `proofs` >> Induct_on `stmts` >>
  rpt gen_tac >> TRY (PairCases_on `h`) >> Cases_on `proofs` >>
  simp [CL_checkDivModCertsF_CheckM_def, CL_checkDivModCerts_CheckM_def,
        CL_divModCertGuardF_eq, CL_mkFEnv_env]
QED

Theorem CL_checkDivModCertsF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (c:CL_Name) (annVal:CL_Expr) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
    CL_checkDivModCertsF_CheckCM ops (CL_mkFEnv env) c annVal stmts proofs =
      CL_checkDivModCerts_CheckCM ops env c annVal stmts proofs
Proof
  rpt gen_tac >> qid_spec_tac `proofs` >> Induct_on `stmts` >>
  rpt gen_tac >> TRY (PairCases_on `h`) >> Cases_on `proofs` >>
  simp [CL_checkDivModCertsF_CheckCM_def, CL_checkDivModCerts_CheckCM_def,
        CL_divModCertGuardF_eq, CL_mkFEnv_env]
QED

(* Lean: ConLeche.checkTypePinsF_eq  Verify_CheckerF.lean:154 *)
Theorem CL_checkTypePinsF_eq_CheckM:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (tps:(CL_Name # CL_Expr) list).
    CL_checkTypePinsF_CheckM ops (CL_mkFEnv env) tps = CL_checkTypePins_CheckM ops env tps
Proof
  rpt gen_tac >> Induct_on `tps` >>
  simp [CL_checkTypePinsF_CheckM_def, CL_checkTypePins_CheckM_def,
        CL_mkFEnv_env, CL_typePinStoredF_eq]
QED

Theorem CL_checkTypePinsF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (tps:(CL_Name # CL_Expr) list).
    CL_checkTypePinsF_CheckCM ops (CL_mkFEnv env) tps = CL_checkTypePins_CheckCM ops env tps
Proof
  rpt gen_tac >> Induct_on `tps` >>
  simp [CL_checkTypePinsF_CheckCM_def, CL_checkTypePins_CheckCM_def,
        CL_mkFEnv_env, CL_typePinStoredF_eq]
QED

(* Lean: ConLeche.checkDivModPinAtF_eq  Verify_CheckerF.lean:163 *)
Theorem CL_checkDivModPinAtF_eq_CheckM:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet).
    CL_checkDivModPinAtF_CheckM ops (CL_mkFEnv env) c value' ps =
      CL_checkDivModPinAt_CheckM ops env c value' ps
Proof
  simp [CL_checkDivModPinAtF_CheckM_def, CL_checkDivModPinAt_CheckM_def,
        CL_mkFEnv_env, CL_checkDivModCertsF_eq_CheckM, CL_checkTypePinsF_eq_CheckM]
QED

Theorem CL_checkDivModPinAtF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet).
    CL_checkDivModPinAtF_CheckCM ops (CL_mkFEnv env) c value' ps =
      CL_checkDivModPinAt_CheckCM ops env c value' ps
Proof
  simp [CL_checkDivModPinAtF_CheckCM_def, CL_checkDivModPinAt_CheckCM_def,
        CL_mkFEnv_env, CL_checkDivModCertsF_eq_CheckCM, CL_checkTypePinsF_eq_CheckCM]
QED

(* Lean: ConLeche.checkDivModPinLoopF_eq  Verify_CheckerF.lean:170 *)
Theorem CL_checkDivModPinLoopF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (c:CL_Name) (value':CL_Expr) (pss:CL_NatOpPinSet list) (tried:CL_String list).
    CL_checkDivModPinLoopF_CheckCM ops (CL_mkFEnv env) c value' pss tried =
      CL_checkDivModPinLoop_CheckCM ops env c value' pss tried
Proof
  rpt gen_tac >> qid_spec_tac `tried` >> Induct_on `pss` >>
  simp [CL_checkDivModPinLoopF_CheckCM_def, CL_checkDivModPinLoop_CheckCM_def,
        CL_divModPinGuardF_eq, CL_divModCertsGuardF_eq, CL_checkDivModPinAtF_eq_CheckCM]
QED

(* Lean: ConLeche.checkDivModPinF_eq  Verify_CheckerF.lean:181 *)
Theorem CL_checkDivModPinF_eq_CheckCM:
  !(pins:CL_NatOpPinSet list) (ops:CL_CheckerOps) (env:CL_Env) (env2:CL_Env) (c:CL_Name).
    CL_checkDivModPinF_CheckCM ops pins (CL_mkFEnv env) (CL_mkFEnv env2) c =
      CL_checkDivModPin_CheckCM ops pins env env2 c
Proof
  simp [CL_checkDivModPinF_CheckCM_def, CL_checkDivModPin_CheckCM_def,
        CL_mkFEnv_findQ, CL_divModEnvGuardF_eq, CL_checkDivModPinLoopF_eq_CheckCM]
QED

(* Lean: ConLeche.checkReducePinF_eq  Verify_CheckerF.lean:188 *)
Theorem CL_checkReducePinF_eq_CheckCM:
  !(ops:CL_CheckerOps) (env:CL_Env) (env2:CL_Env) (c:CL_Name) (value:CL_Expr).
    CL_checkReducePinF_CheckCM ops (CL_mkFEnv env) (CL_mkFEnv env2) c value =
      CL_checkReducePin_CheckCM ops env env2 c value
Proof
  simp [CL_checkReducePinF_CheckCM_def, CL_checkReducePin_CheckCM_def,
        CL_mkFEnv_env, CL_reduceStoredOkF_eq, CL_reduceElemOkF_eq, CL_reducePinGuardF_eq]
QED

(* Lean: ConLeche.push_mkFEnv  Verify_CheckerF.lean:204 *)
Theorem CL_push_mkFEnv:
  !(env:CL_Env) (ci:CL_ConstantInfo).
    CL_FEnv_push (CL_mkFEnv env) ci = CL_mkFEnv <| consts := (ci :: env.consts) ; tables := env.tables |>
Proof
  rpt gen_tac >> irule CL_FEnv_ext_parts >>
  simp [CL_FEnv_ok_push, CL_FEnv_ok_mkFEnv] >>
  simp [CL_FEnv_push_def,
        CL_mkFEnv_def, CL_FEnv_ofParts_def, CL_mkIdxGo_def]
QED
