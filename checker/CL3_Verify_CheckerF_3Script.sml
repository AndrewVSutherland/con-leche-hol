Theory CL3_Verify_CheckerF_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_EnvBound_1
  CL3_Kernel_DeclCheck_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.checkConstantValF_eq *)
Theorem CL_checkConstantValF_eq_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
       CL_checkConstantValF_FueledM ops (CL_mkFEnv env) cv a b c =
         CL_checkConstantVal_FueledM ops env cv a b c)
Proof
  simp [CL_checkConstantValF_FueledM_def, CL_checkConstantVal_FueledM_def,
        CL_mkFEnv_findQ, CL_mkFEnv_env, CL_constsResolveF_eq, CL_mkFEnv_strLit]
QED

(* Aux: added instances of ConLeche.checkDivModCertsF_eq *)
Theorem CL_checkDivModCertsF_eq_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(env:CL_Env) (c:CL_Name) (annVal:CL_Expr) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
       CL_checkDivModCertsF_FueledM ops (CL_mkFEnv env) c annVal stmts proofs =
         CL_checkDivModCerts_FueledM ops env c annVal stmts proofs)
Proof
  gen_tac >> strip_tac >> gen_tac >> gen_tac >> gen_tac >>
  Induct_on `stmts` >-
    (Cases_on `proofs` >> simp [CL_checkDivModCertsF_FueledM_def,
                               CL_checkDivModCerts_FueledM_def]) >>
  rpt gen_tac >>
  rename1 `CL_checkDivModCertsF_FueledM _ _ _ _ (p::rest) proofs = _` >>
  PairCases_on `p` >> Cases_on `proofs` >>
  simp [CL_checkDivModCertsF_FueledM_def, CL_checkDivModCerts_FueledM_def,
        CL_divModCertGuardF_eq, CL_mkFEnv_env]
QED

(* Aux: added instances of ConLeche.checkTypePinsF_eq *)
Theorem CL_checkTypePinsF_eq_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(env:CL_Env) (tps:(CL_Name # CL_Expr) list).
       CL_checkTypePinsF_FueledM ops (CL_mkFEnv env) tps = CL_checkTypePins_FueledM ops env tps)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `tps` >>
  simp [CL_checkTypePinsF_FueledM_def, CL_checkTypePins_FueledM_def,
        CL_mkFEnv_env, CL_typePinStoredF_eq]
QED

(* Aux: added instances of ConLeche.checkDivModPinAtF_eq *)
Theorem CL_checkDivModPinAtF_eq_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(env:CL_Env) (c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet).
       CL_checkDivModPinAtF_FueledM ops (CL_mkFEnv env) c value' ps =
         CL_checkDivModPinAt_FueledM ops env c value' ps)
Proof
  gen_tac >> disch_tac >>
  qspec_then `ops` mp_tac CL_checkDivModCertsF_eq_FueledM >>
  (impl_tac >- (first_assum ACCEPT_TAC)) >> strip_tac >>
  qspec_then `ops` mp_tac CL_checkTypePinsF_eq_FueledM >>
  (impl_tac >- (first_assum ACCEPT_TAC)) >> strip_tac >>
  simp [CL_checkDivModPinAtF_FueledM_def, CL_checkDivModPinAt_FueledM_def,
        CL_mkFEnv_env]
QED

