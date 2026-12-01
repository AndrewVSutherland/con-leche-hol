Theory CL3_Verify_DivModInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Error CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Checker CLT3_Kernel_CoreDefs
  CLT3_Kernel_NatOpPinSet CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CL_Kernel_Expr_2
  CL3_Kernel_Checker_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.CertRuns  Verify_DivModInv.lean:28 *)
Inductive CL_CertRuns:
[CL_CertRuns_nil:]
  (CL_CertRuns P [] [])
[CL_CertRuns_cons:]
  (!(st:CL_Expr list # CL_Expr) (proof:CL_Expr) (srest:(CL_Expr list # CL_Expr) list) (prest:CL_Expr list).
     P st proof /\ CL_CertRuns P srest prest ==> CL_CertRuns P (st :: srest) (proof :: prest))
End

(* Lean: ConLeche.CertRunFacts  Verify_DivModInv.lean:37 *)
Definition CL_CertRunFacts_def:
  (CL_CertRunFacts : CL_CheckMode -> CL_Env -> num -> CL_Name -> CL_Expr -> CL_Expr list # CL_Expr -> CL_Expr -> bool)
    (mode:CL_CheckMode)
    (env:CL_Env)
    (FF:num)
    (c:CL_Name)
    (annVal:CL_Expr)
    (st:CL_Expr list # CL_Expr)
    (proof:CL_Expr) <=>
    CL_divModCertGuard env c annVal (FST st) (SND st) proof /\
    (?(tp:CL_Expr).
       CL_inferTypeCore mode F env FF 4
         (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
            (MAP (CL_Expr_substConst0 c annVal) (FST st))) =
         CL_Except_ok tp /\
       CL_isDefEqCore mode F env FF 4 tp (CL_Expr_substConst0 c annVal (SND st)) = CL_Except_ok T)
End

(* Lean: ConLeche.checkDivModCerts_inv  Verify_DivModInv.lean:47 *)
Theorem CL_checkDivModCerts_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (c:CL_Name) (annVal:CL_Expr) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
    CL_checkDivModCerts_CheckM (CL_fueledOps mode FF) env c annVal stmts proofs = CL_Except_ok T ==>
    CL_CertRuns (CL_CertRunFacts mode env FF c annVal) stmts proofs
Proof
  rpt gen_tac >> qid_spec_tac `proofs` >> Induct_on `stmts`
  >- (Cases >> simp [Once CL_checkDivModCerts_CheckM_def, CL_CertRuns_nil])
  >> Cases >> Cases
  >- simp [Once CL_checkDivModCerts_CheckM_def]
  >> ONCE_REWRITE_TAC [CL_checkDivModCerts_CheckM_def]
  >> simp [CL_fueledOps_def] >> IF_CASES_TAC >> simp []
  >> rw [CL_Except_bind_ok, AllCaseEqs()]
  >> irule CL_CertRuns_cons
  >> conj_tac
  >- (simp [CL_CertRunFacts_def] >> metis_tac [])
  >> fs [CL_fueledOps_def] >> metis_tac []
QED

(* Lean: ConLeche.checkDivModPinAt_inv  Verify_DivModInv.lean:85 *)
Theorem CL_checkDivModPinAt_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet).
    CL_checkDivModPinAt_CheckM (CL_fueledOps mode FF) env c value' ps = CL_Except_ok T ==>
    CL_isDefEqCore mode F env FF 0 value' (CL_divModDeclPin ps c) = CL_Except_ok T /\
    CL_checkDivModCerts_CheckM (CL_fueledOps mode FF) env c value' (CL_divModCertStmts c)
      (CL_divModCertProofs ps c) =
      CL_Except_ok T
Proof
  rw [CL_checkDivModPinAt_CheckM_def, CL_fueledOps_def,
      CL_Except_bind_ok, AllCaseEqs()]
  >> fs []
QED

(* Lean: ConLeche.checkDivModPinLoop_inv  Verify_DivModInv.lean:115 *)
Theorem CL_checkDivModPinLoop_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (c:CL_Name) (value':CL_Expr) (u:unit) (pss:CL_NatOpPinSet list) (tried:CL_String list).
    CL_checkDivModPinLoop_CheckM (CL_fueledOps mode FF) env c value' pss tried = CL_Except_ok u ==>
    (?(ps:CL_NatOpPinSet).
       MEM ps pss /\
       (CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value') /\
       CL_checkDivModPinAt_CheckM (CL_fueledOps mode FF) env c value' ps = CL_Except_ok T)
Proof
  rpt gen_tac >> Cases_on `u` >> qid_spec_tac `tried` >> Induct_on `pss`
  >- simp [Once CL_checkDivModPinLoop_CheckM_def]
  >> rpt gen_tac
  >> ONCE_REWRITE_TAC [CL_checkDivModPinLoop_CheckM_def]
  >> IF_CASES_TAC
  >- (rw [CL_Except_bind_ok]
      >> rename1 `CL_checkDivModPinAt_CheckM _ _ _ _ _ = CL_Except_ok r`
      >> Cases_on `r` >> fs [] >> metis_tac [])
  >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.checkDivModPin_inv  Verify_DivModInv.lean:145 *)
Theorem CL_checkDivModPin_inv:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (FF:num) (c:CL_Name) (u:unit).
    CL_checkDivModPin_CheckM (CL_fueledOps mode FF) pins env env2 c = CL_Except_ok u ==>
    CL_divModEnvGuard env2 c /\
    (?(cv':CL_ConstantVal) (value':CL_Expr) (hint':CL_ReducibilityHint).
       CL_Env_findQ env2 c = SOME (CL_ConstantInfo_defnInfo cv' value' hint') /\
       (?(ps:CL_NatOpPinSet).
          MEM ps pins /\
          (CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value') /\
          CL_isDefEqCore mode F env FF 0 value' (CL_divModDeclPin ps c) = CL_Except_ok T /\
          CL_checkDivModCerts_CheckM (CL_fueledOps mode FF) env c value' (CL_divModCertStmts c)
            (CL_divModCertProofs ps c) =
            CL_Except_ok T))
Proof
  rw [CL_checkDivModPin_CheckM_def]
  >> Cases_on `CL_Env_findQ env2 c` >> fs []
  >> Cases_on `x` >> fs []
  >> drule CL_checkDivModPinLoop_inv >> strip_tac
  >> drule CL_checkDivModPinAt_inv >> metis_tac []
QED

Theorem divmod_ascii_char_inj[local]:
  !m n. m < 55296 /\ n < 55296 ==>
        (CL_Char_ofNatAux m = CL_Char_ofNatAux n <=> m = n)
Proof
  rpt gen_tac >> strip_tac
  >> `CL_Char_toNat (CL_Char_ofNatAux m) = m /\
      CL_Char_toNat (CL_Char_ofNatAux n) = n` by
       (conj_tac >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp [])
  >> metis_tac []
QED

(* Lean: ConLeche.natDivModNames_ne_env  Verify_DivModInv.lean:182 *)
Theorem CL_natDivModNames_ne_env:
  !(c:CL_Name).
    MEM c CL_natDivModNames ==>
    c <> CL_natName /\
    c <> CL_natZeroName /\
    c <> CL_natSuccName /\
    c <> CL_boolName /\
    c <> CL_boolTrueName /\
    c <> CL_boolFalseName /\
    c <> CL_eqName /\
    c <> CL_natBleName /\
    c <> CL_natSubName /\
    c <> CL_natPredName /\
    c <> CL_natBeqName
Proof
  simp [CL_natDivModNames_def] >> gen_tac >> strip_tac >> gvs [] >> EVAL_TAC
  >> simp [divmod_ascii_char_inj]
QED

(* Lean: ConLeche.divModEnvGuard_inv  Verify_DivModInv.lean:196 *)
Theorem CL_divModEnvGuard_inv:
  !(env2:CL_Env) (c:CL_Name).
    CL_divModEnvGuard env2 c ==>
    CL_natOpGuard env2 c /\
    CL_natOpStoredOk env2 c /\
    IS_SOME (CL_Env_findQ env2 CL_eqName) /\
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env2 CL_boolTrueName = SOME ci /\
       (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []) /\
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env2 CL_boolFalseName = SOME ci /\
       (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName [])
Proof
  rpt gen_tac
  >> Cases_on `CL_Env_findQ env2 CL_boolTrueName`
  >> Cases_on `CL_Env_findQ env2 CL_boolFalseName`
  >> simp [CL_divModEnvGuard_def]
QED
