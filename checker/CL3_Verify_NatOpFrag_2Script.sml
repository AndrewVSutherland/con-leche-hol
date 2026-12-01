Theory CL3_Verify_NatOpFrag_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env
  CLT3_Kernel_CoreDefs CL_Kernel_Expr_2 CL_Kernel_Name_1 CL_EvalLemmas CL3_Verify_NatOpFrag_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natOpEquations_frag  Verify_NatOpFrag.lean:88 *)
Theorem CL_Verify_natOpEquations_frag:
  !(env:CL_Env) (c:CL_Name).
    CL_Verify_storedNoLevels env CL_natZeroName ==>
    CL_Verify_storedNoLevels env CL_natSuccName ==>
    (!(n:CL_Name). MEM n (CL_natOpDeps c) ==> n <> c ==> CL_Verify_storedNoLevels env n) ==>
    (c = CL_natBeqName \/ c = CL_natBleName ==> CL_Verify_storedNoLevels env CL_boolTrueName) ==>
    (c = CL_natBeqName \/ c = CL_natBleName ==> CL_Verify_storedNoLevels env CL_boolFalseName) ==>
    (!(eq:CL_Expr # CL_Expr).
       MEM eq (CL_natOpEquations 0 c) ==>
       CL_Verify_natFragOk env c (FST eq) /\ CL_Verify_natFragOk env c (SND eq))
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >>
  `!n. CL_Verify_storedNoLevels env n ==>
       CL_Verify_natFragOk env c (CL_Expr_const n [])` by
    (simp [CL_Verify_storedNoLevels_def, CL_Verify_natFragOk_def] >>
     gen_tac >> CASE_TAC >> simp [listTheory.NULL_EQ]) >>
  `!f a. CL_Verify_natFragOk env c (CL_Expr_app f a) <=>
         CL_Verify_natFragOk env c f /\ CL_Verify_natFragOk env c a` by
    simp [CL_Verify_natFragOk_def] >>
  `CL_Verify_natFragOk env c (CL_Expr_fvar 0 (CL_Expr_const CL_natName [])) /\
   CL_Verify_natFragOk env c (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])) /\
   CL_Verify_natFragOk env c (CL_Expr_const c [])` by
    simp [CL_Verify_natFragOk_def] >>
  `!n. MEM n (CL_natOpDeps c) /\ n <> c ==>
       CL_Verify_natFragOk env c (CL_Expr_const n [])` by metis_tac [] >>
  `CL_natPredName <> CL_natSubName /\ CL_natAddName <> CL_natMulName /\
   CL_natMulName <> CL_natPowName` by
    simp [CL_natPredName_def, CL_natSubName_def, CL_natAddName_def,
          CL_natMulName_def, CL_natPowName_def, CL_EvalLemmasTheory.CL_Str_11] >>
  simp [CL_natOpEquations_def] >>
  rpt (COND_CASES_TAC >> simp []) >>
  strip_tac >> gvs [] >>
  fs [CL_natOpDeps_def] >> metis_tac []
QED
