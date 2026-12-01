Theory CL3_Verify_NatOpFrag_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Basis_Names CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_EnvGuards_1
  CL3_Kernel_CoreDefs_1 CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.storedNoLevels_exists  Verify_NatOpFrag.lean:199 *)
Theorem CL_Verify_storedNoLevels_exists:
  !(env:CL_Env) (n:CL_Name).
    CL_Verify_storedNoLevels env n ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = [])
Proof
  rw [CL_Verify_storedNoLevels_def] >>
  Cases_on `CL_Env_findQ env n` >> gvs [NULL_EQ]
QED

(* Lean: ConLeche.Verify.storedNoLevels_of_cons  Verify_NatOpFrag.lean:213 *)
Theorem CL_Verify_storedNoLevels_of_cons:
  !(env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name) (n:CL_Name).
    CL_ConstantInfo_name ci = c ==>
    n <> c ==>
    CL_Verify_storedNoLevels <| consts := (ci :: env.consts) ; tables := env.tables |> n ==>
    CL_Verify_storedNoLevels env n
Proof
  Cases_on `env` >>
  rw [CL_Verify_storedNoLevels_def, CL_Env_findQ_def, FIND_thm] >> fs []
QED

(* Lean: ConLeche.Verify.ne_of_mem_natOpNames  Verify_NatOpFrag.lean:219 *)
Theorem CL_Verify_ne_of_mem_natOpNames:
  !(n:CL_Name) (c:CL_Name). EVERY (\(x:CL_Name). n <> x) CL_natOpNames ==> MEM c CL_natOpNames ==> n <> c
Proof
  simp [EVERY_MEM] >> metis_tac []
QED

(* Lean: ConLeche.Verify.storedNoLevels_of_ctorOk  Verify_NatOpFrag.lean:227 *)
Theorem CL_Verify_storedNoLevels_of_ctorOk:
  !(env:CL_Env) (n:CL_Name).
    CL_natZeroOk (CL_Env_findQ env n) \/ CL_natSuccOk (CL_Env_findQ env n) ==>
    CL_Verify_storedNoLevels env n
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Verify_storedNoLevels_def] >>
  Cases_on `CL_Env_findQ env n` >- gvs [CL_natZeroOk_def, CL_natSuccOk_def] >>
  Cases_on `x` >>
  simp [CL_natZeroOk_def, CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def] >>
  strip_tac >> fs []
QED

(* Lean: ConLeche.Verify.natOpGuard_stored  Verify_NatOpFrag.lean:243 *)
Theorem CL_Verify_natOpGuard_stored:
  !(env:CL_Env) (c:CL_Name).
    CL_natOpGuard env c ==>
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    CL_Verify_storedNoLevels env CL_natName /\
    CL_Verify_storedNoLevels env CL_natZeroName /\
    CL_Verify_storedNoLevels env CL_natSuccName /\
    (!(n:CL_Name). MEM n (CL_natOpDeps c) ==> CL_Verify_storedNoLevels env n) /\
    ((c = CL_natBeqName \/ c = CL_natBleName) \/ MEM c CL_natDivModNames ==>
     CL_Verify_storedNoLevels env CL_boolTrueName /\ CL_Verify_storedNoLevels env CL_boolFalseName)
Proof
  rpt gen_tac >> REWRITE_TAC [CL_natOpGuard_def, CL_natLitSupported_def] >>
  strip_tac >> strip_tac >> rpt conj_tac
  >- (simp [CL_Verify_storedNoLevels_def] >>
      Cases_on `CL_Env_findQ env CL_natName` >- gvs [CL_natIndOk_def] >>
      Cases_on `x` >> gvs [CL_natIndOk_def, CL_ConstantInfo_toConstantVal_def])
  >- metis_tac [CL_Verify_storedNoLevels_of_ctorOk]
  >- metis_tac [CL_Verify_storedNoLevels_of_ctorOk]
  >- (rpt strip_tac >>
      `CL_natOpPinnedOk env n` by metis_tac [EVERY_MEM] >>
      Cases_on `CL_Env_findQ env n` >>
      gvs [CL_natOpPinnedOk_def, CL_Verify_storedNoLevels_def])
  >- (disch_tac >> fs [] >>
      simp [CL_Verify_storedNoLevels_def] >> conj_tac >> BasicProvers.TOP_CASE_TAC >> gvs [])
QED
