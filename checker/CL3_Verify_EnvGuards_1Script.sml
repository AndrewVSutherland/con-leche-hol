Theory CL3_Verify_EnvGuards_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CL_Kernel_Name_1 CL_Kernel_Expr_2 CL3_Kernel_CoreDefs_1 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natOpGuard_inv  Verify_EnvGuards.lean:238 *)
Theorem CL_natOpGuard_inv:
  !(env:CL_Env) (c:CL_Name).
    CL_natOpGuard env c ==>
    CL_natLitSupported env /\
    (!(n:CL_Name). MEM n (CL_natOpDeps c) ==> IS_SOME (CL_Env_findQ env n)) /\
    (c = CL_natBeqName \/ c = CL_natBleName \/ MEM c CL_natDivModNames ==>
     (?(ciT:CL_ConstantInfo).
        CL_Env_findQ env CL_boolTrueName = SOME ciT /\ (CL_ConstantInfo_toConstantVal ciT).levelParams = []) /\
     (?(ciF:CL_ConstantInfo).
        CL_Env_findQ env CL_boolFalseName = SOME ciF /\ (CL_ConstantInfo_toConstantVal ciF).levelParams = []))
Proof
  rpt gen_tac >>
  Cases_on `CL_Env_findQ env CL_boolTrueName` >>
  Cases_on `CL_Env_findQ env CL_boolFalseName` >>
  gvs [CL_natOpGuard_def, DISJ_ASSOC, EVERY_MEM, NULL_EQ] >> metis_tac []
QED
(* Lean: ConLeche.natOpGuard_boolTy  Verify_EnvGuards.lean:278 *)
Theorem CL_natOpGuard_boolTy:
  !(env:CL_Env) (c:CL_Name).
    CL_natOpGuard env c ==>
    c = CL_natBeqName \/ c = CL_natBleName \/ MEM c CL_natDivModNames ==>
    (?(ciT:CL_ConstantInfo).
       CL_Env_findQ env CL_boolTrueName = SOME ciT /\
       (CL_ConstantInfo_toConstantVal ciT).type = CL_Expr_const CL_boolName []) /\
    (?(ciF:CL_ConstantInfo).
       CL_Env_findQ env CL_boolFalseName = SOME ciF /\
       (CL_ConstantInfo_toConstantVal ciF).type = CL_Expr_const CL_boolName [])
Proof
  rpt gen_tac >>
  Cases_on `CL_Env_findQ env CL_boolTrueName` >>
  Cases_on `CL_Env_findQ env CL_boolFalseName` >>
  gvs [CL_natOpGuard_def, DISJ_ASSOC] >> metis_tac []
QED
(* Lean: ConLeche.natOpPinnedOk  Verify_EnvGuards.lean:325 *)
Definition CL_natOpPinnedOk_def:
  (CL_natOpPinnedOk : CL_Env -> CL_Name -> bool) (env:CL_Env) (n:CL_Name) <=>
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) =>
          NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
          CL_natOpTyPinned env n (CL_ConstantInfo_toConstantVal ci).type
    | NONE => F
End
(* Lean: ConLeche.natOpStoredOk_inv  Verify_EnvGuards.lean:335 *)
Theorem CL_natOpStoredOk_inv:
  !(env:CL_Env) (n:CL_Name).
    CL_natOpStoredOk env n ==>
    (?(cv:CL_ConstantVal) (v:CL_Expr) (hh:CL_ReducibilityHint).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hh) /\
       cv.levelParams = [] /\
       CL_natOpTyPinned env n cv.type)
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env n` >>
  simp [CL_natOpStoredOk_def] >> Cases_on `x` >>
  simp [CL_natOpStoredOk_def, NULL_EQ]
QED
(* Lean: ConLeche.natOpPinnedOk_inv  Verify_EnvGuards.lean:349 *)
Theorem CL_natOpPinnedOk_inv:
  !(env:CL_Env) (n:CL_Name).
    CL_natOpPinnedOk env n ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci /\
       (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
       CL_natOpTyPinned env n (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env n` >>
  simp [CL_natOpPinnedOk_def, NULL_EQ]
QED
(* Lean: ConLeche.natOpPinnedOk_of  Verify_EnvGuards.lean:363 *)
Theorem CL_natOpPinnedOk_of:
  !(env:CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==>
    (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
    CL_natOpTyPinned env n (CL_ConstantInfo_toConstantVal ci).type ==>
    CL_natOpPinnedOk env n
Proof
  rw [CL_natOpPinnedOk_def]
QED
(* Lean: ConLeche.natOpPinnedOk_of_storedOk  Verify_EnvGuards.lean:373 *)
Theorem CL_natOpPinnedOk_of_storedOk:
  !(env:CL_Env) (n:CL_Name). CL_natOpStoredOk env n ==> CL_natOpPinnedOk env n
Proof
  rpt strip_tac >> drule CL_natOpStoredOk_inv >>
  strip_tac >> fs [CL_natOpPinnedOk_def, CL_ConstantInfo_toConstantVal_def]
QED
(* Lean: ConLeche.natOpDepsOk_inv  Verify_EnvGuards.lean:379 *)
Theorem CL_natOpDepsOk_inv:
  !(env:CL_Env) (c:CL_Name).
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    (!(n:CL_Name).
       MEM n (CL_natOpDeps c) ==>
       (?(ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = []))
Proof
  simp [EVERY_MEM] >> metis_tac [CL_natOpPinnedOk_inv]
QED
(* Lean: ConLeche.not_mem_natOpNames_of  Verify_EnvGuards.lean:388 *)
Theorem CL_not_mem_natOpNames_of:
  !(n:CL_Name). ~CL_natOpName n ==> ~MEM n CL_natOpNames /\ ~MEM n CL_natDivModNames
Proof
  simp [CL_natOpName_def]
QED
(* Lean: ConLeche.natOpDeps_mem  Verify_EnvGuards.lean:397 *)
Theorem CL_natOpDeps_mem:
  !(c:CL_Name) (n:CL_Name).
    MEM c CL_natOpNames \/ MEM c CL_natDivModNames ==>
    MEM n (CL_natOpDeps c) ==>
    MEM n CL_natOpNames \/ MEM n CL_natDivModNames
Proof
  simp [CL_natOpNames_def, CL_natDivModNames_def] >>
  rpt strip_tac >>
  gvs [CL_natOpDeps_def, CL_EvalLemmasTheory.CL_Str_11,
       CL_natPredName_def,
       CL_natAddName_def,
       CL_natSubName_def,
       CL_natMulName_def,
       CL_natPowName_def,
       CL_natBeqName_def,
       CL_natBleName_def,
       CL_natDivName_def,
       CL_natModName_def,
       CL_natGcdName_def,
       CL_natLandName_def,
       CL_natLorName_def,
       CL_natXorName_def,
       CL_natShiftLeftName_def,
       CL_natShiftRightName_def]
QED
(* Lean: ConLeche.mem_natOpDeps_self  Verify_EnvGuards.lean:408 *)
Theorem CL_mem_natOpDeps_self:
  !(c:CL_Name). MEM c CL_natOpNames \/ MEM c CL_natDivModNames ==> MEM c (CL_natOpDeps c)
Proof
  simp [CL_natOpNames_def, CL_natDivModNames_def] >>
  rpt strip_tac >>
  simp [CL_natOpDeps_def, CL_EvalLemmasTheory.CL_Str_11,
       CL_natPredName_def,
       CL_natAddName_def,
       CL_natSubName_def,
       CL_natMulName_def,
       CL_natPowName_def,
       CL_natBeqName_def,
       CL_natBleName_def,
       CL_natDivName_def,
       CL_natModName_def,
       CL_natGcdName_def,
       CL_natLandName_def,
       CL_natLorName_def,
       CL_natXorName_def,
       CL_natShiftLeftName_def,
       CL_natShiftRightName_def]
QED
(* Lean: ConLeche.natOpTyPinned_of_deps  Verify_EnvGuards.lean:417 *)
Theorem CL_natOpTyPinned_of_deps:
  !(env:CL_Env) (c:CL_Name) (ci:CL_ConstantInfo).
    MEM c CL_natOpNames \/ MEM c CL_natDivModNames ==>
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    CL_Env_findQ env c = SOME ci ==>
    CL_natOpTyPinned env c (CL_ConstantInfo_toConstantVal ci).type
Proof
  rpt strip_tac >>
  `MEM c (CL_natOpDeps c)` by metis_tac [CL_mem_natOpDeps_self] >>
  `CL_natOpPinnedOk env c` by fs [EVERY_MEM] >>
  drule CL_natOpPinnedOk_inv >> fs []
QED
