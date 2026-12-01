Theory CL3_Verify_CheckerF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT3_Kernel_DeclCheck CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Nat CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT3_Kernel_CoreDefs CL3_Verify_EnvBound_1 CL3_Kernel_DeclCheck_1 CL3_Kernel_CoreDefs_1
  CL3_Kernel_StdAxioms_1 CL3_Kernel_TrustAxioms_1 CL3_Kernel_Checker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.mkFEnv_find?_fun  Verify_CheckerF.lean:24 *)
Theorem CL_mkFEnv_findQ_fun:
  !(env:CL_Env). CL_FEnv_findQ (CL_mkFEnv env) = CL_Env_findQ env
Proof
  simp [FUN_EQ_THM, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.mkFEnv_env  Verify_CheckerF.lean:29 *)
Theorem CL_mkFEnv_env:
  !(env:CL_Env). (CL_mkFEnv env).env = env
Proof
  simp [CL_mkFEnv_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.constsResolveF_eq  Verify_CheckerF.lean:34 *)
Theorem CL_constsResolveF_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Expr_constsResolveF (CL_mkFEnv env) e <=> CL_Expr_constsResolve env e
Proof
  gen_tac >> Induct >> simp [CL_Expr_constsResolveF_def, CL_Expr_constsResolve_def, CL_mkFEnv_findQ] >> Cases >> simp [CL_Expr_constsResolveF_def, CL_Expr_constsResolve_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.natOpCodF_eq  Verify_CheckerF.lean:63 *)
Theorem CL_natOpCodF_eq:
  !(env:CL_Env) (c:CL_Name) (e:CL_Expr). CL_natOpCodF (CL_mkFEnv env) c e <=> CL_natOpCod env c e
Proof
  simp [CL_natOpCodF_def, CL_natOpCod_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.natOpTyPinnedF_eq  Verify_CheckerF.lean:67 *)
Theorem CL_natOpTyPinnedF_eq:
  !(env:CL_Env) (c:CL_Name) (ty:CL_Expr).
    CL_natOpTyPinnedF (CL_mkFEnv env) c ty <=> CL_natOpTyPinned env c ty
Proof
  simp [CL_natOpTyPinnedF_def, CL_natOpTyPinned_def, CL_natOpCodF_eq]
QED

(* Lean: ConLeche.natOpStoredOkF_eq  Verify_CheckerF.lean:71 *)
Theorem CL_natOpStoredOkF_eq:
  !(env:CL_Env) (n:CL_Name). CL_natOpStoredOkF (CL_mkFEnv env) n <=> CL_natOpStoredOk env n
Proof
  simp [CL_natOpStoredOkF_def, CL_natOpStoredOk_def, CL_mkFEnv_findQ, CL_natOpTyPinnedF_eq]
QED

(* Lean: ConLeche.stdAxiomOkF_eq  Verify_CheckerF.lean:76 *)
Theorem CL_stdAxiomOkF_eq:
  !(env:CL_Env) (cv:CL_ConstantVal). CL_stdAxiomOkF (CL_mkFEnv env) cv <=> CL_stdAxiomOk env cv
Proof
  simp [CL_stdAxiomOkF_def, CL_stdAxiomOk_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.trustCompilerOkF_eq  Verify_CheckerF.lean:80 *)
Theorem CL_trustCompilerOkF_eq:
  !(env:CL_Env) (cv:CL_ConstantVal). CL_trustCompilerOkF (CL_mkFEnv env) cv <=> CL_trustCompilerOk env cv
Proof
  simp [CL_trustCompilerOkF_def, CL_trustCompilerOk_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.reduceStoredOkF_eq  Verify_CheckerF.lean:84 *)
Theorem CL_reduceStoredOkF_eq:
  !(env:CL_Env) (c:CL_Name). CL_reduceStoredOkF (CL_mkFEnv env) c <=> CL_reduceStoredOk env c
Proof
  simp [CL_reduceStoredOkF_def, CL_reduceStoredOk_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.reduceElemOkF_eq  Verify_CheckerF.lean:88 *)
Theorem CL_reduceElemOkF_eq:
  !(env:CL_Env) (c:CL_Name). CL_reduceElemOkF (CL_mkFEnv env) c <=> CL_reduceElemOk env c
Proof
  simp [CL_reduceElemOkF_def, CL_reduceElemOk_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.ofReduceAxOkF_eq  Verify_CheckerF.lean:92 *)
Theorem CL_ofReduceAxOkF_eq:
  !(env:CL_Env) (cv:CL_ConstantVal). CL_ofReduceAxOkF (CL_mkFEnv env) cv <=> CL_ofReduceAxOk env cv
Proof
  simp [CL_ofReduceAxOkF_def, CL_ofReduceAxOk_def, CL_mkFEnv_findQ, CL_reduceElemOkF_eq, CL_reduceStoredOkF_eq]
QED

(* Lean: ConLeche.reducePinGuardF_eq  Verify_CheckerF.lean:97 *)
Theorem CL_reducePinGuardF_eq:
  !(env:CL_Env) (c:CL_Name). CL_reducePinGuardF (CL_mkFEnv env) c <=> CL_reducePinGuard env c
Proof
  simp [CL_reducePinGuardF_def, CL_reducePinGuard_def, CL_constsResolveF_eq]
QED

(* Lean: ConLeche.divModEnvGuardF_eq  Verify_CheckerF.lean:101 *)
Theorem CL_divModEnvGuardF_eq:
  !(env:CL_Env) (c:CL_Name). CL_divModEnvGuardF (CL_mkFEnv env) c <=> CL_divModEnvGuard env c
Proof
  simp [CL_divModEnvGuardF_def, CL_divModEnvGuard_def, CL_mkFEnv_findQ, CL_natOpGuardF_eq, CL_natOpStoredOkF_eq]
QED

(* Lean: ConLeche.divModCertGuardF_eq  Verify_CheckerF.lean:106 *)
Theorem CL_divModCertGuardF_eq:
  !(env:CL_Env) (c:CL_Name) (annVal:CL_Expr) (hyps:CL_Expr list) (eqE:CL_Expr) (proof:CL_Expr).
    CL_divModCertGuardF (CL_mkFEnv env) c annVal hyps eqE proof <=>
      CL_divModCertGuard env c annVal hyps eqE proof
Proof
  simp [CL_divModCertGuardF_def, CL_divModCertGuard_def, CL_constsResolveF_eq]
QED
