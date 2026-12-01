Theory CL3_Model_NatEqs_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Expr CL_Kernel_Expr_2
  CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CL3_Verify_EnvGuards_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_CoreDefs_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natOpPinnedOk_descend  Model_NatEqs.lean:787 *)
Theorem CL_Model_natOpPinnedOk_descend:
  !(env:CL_Env) (c0:CL_ConstantInfo) (n:CL_Name).
    n <> CL_ConstantInfo_name c0 ==>
    CL_natOpPinnedOk <| consts := (c0 :: env.consts) ; tables := env.tables |> n ==>
    (?(cin:CL_ConstantInfo).
       CL_Env_findQ env n = SOME cin /\
       (CL_ConstantInfo_toConstantVal cin).levelParams = [] /\
       CL_natOpTyPinned <| consts := (c0 :: env.consts) ; tables := env.tables |> n
         (CL_ConstantInfo_toConstantVal cin).type)
Proof
  rpt gen_tac >> strip_tac >>
  `CL_ConstantInfo_name c0 <> n` by metis_tac [] >>
  disch_then (mp_tac o MATCH_MP CL_natOpPinnedOk_inv) >>
  STRUCT_CASES_TAC (Q.SPEC `env` CL_Env_literal_nchotomy) >>
  simp [CL_Env_findQ_cons]
QED

(* Lean: ConLeche.Model.natOpCodN  Model_NatEqs.lean:806 *)
Definition CL_Model_natOpCodN_def:
  (CL_Model_natOpCodN : CL_Name -> CL_Name) (c:CL_Name) =
    if c = CL_natBeqName \/ c = CL_natBleName then CL_boolName else CL_natName
End

(* Lean: ConLeche.Model.constsBound_of_natFragOk  Model_NatEqs.lean:812 *)
Theorem CL_Model_constsBound_of_natFragOk:
  !(env:CL_Env) (c:CL_Name).
    IS_SOME (CL_Env_findQ env c) ==>
    IS_SOME (CL_Env_findQ env CL_natName) ==>
    (!(e:CL_Expr). CL_Verify_natFragOk env c e ==> CL_Verify_ConstsBound env e)
Proof
  rpt gen_tac >> ntac 2 strip_tac >> Induct >>
  simp [CL_Verify_natFragOk_def, CL_Verify_ConstsBound_def] >>
  rpt gen_tac >> strip_tac >> gvs [CL_Verify_ConstsBound_def] >>
  qmatch_goalsub_rename_tac `IS_SOME (CL_Env_findQ env nn)` >>
  Cases_on `CL_Env_findQ env nn` >> gvs []
QED

(* Lean: ConLeche.Model.natOpEquations_frag_of_guard  Model_NatEqs.lean:853 *)
Theorem CL_Model_natOpEquations_frag_of_guard:
  !(env:CL_Env) (c:CL_Name).
    CL_natOpGuard env c ==>
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    (!(eq:CL_Expr # CL_Expr).
       MEM eq (CL_natOpEquations 0 c) ==>
       CL_Verify_natFragOk env c (FST eq) /\ CL_Verify_natFragOk env c (SND eq))
Proof
  rpt gen_tac >> ntac 2 strip_tac >>
  drule_all CL_Verify_natOpGuard_stored >> strip_tac >>
  rpt strip_tac >> metis_tac [CL_Verify_natOpEquations_frag]
QED
