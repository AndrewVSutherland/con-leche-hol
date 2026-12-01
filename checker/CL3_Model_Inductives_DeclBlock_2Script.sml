Theory CL3_Model_Inductives_DeclBlock_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit
  CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_BlockStageTables_1 CL3_Model_Inductives_BlockStageTables_2
  CL3_Model_Inductives_BlockStageTables_3 CL3_Model_Inductives_DeclBlock_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockTablesCore.consRecs  Model_Inductives_DeclBlock.lean:53 *)
Theorem CL_Model_BlockTablesCore_consRecs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envR:CL_Env) (mC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mC ==>
       (!(mR:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L envR mR ==>
          (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_BlockTablesCore L envC mC d lps formersAll p1 isRec A ==>
             (!(n:CL_Name). IS_SOME (CL_Env_findQ envC n) ==> mR n = mC n) ==>
             (!(n:CL_Name) (c:CL_ConstantInfo).
                CL_Env_findQ envC n = SOME c ==> CL_Env_findQ envR n = SOME c) ==>
             (!(psi:CL_Name -> num) (dd:num) (e:CL_Expr).
                CL_Verify_ConstsBound envC e ==>
                CL_Verify_denote mR envR psi dd e = CL_Verify_denote mC envC psi dd e) ==>
             CL_Model_BlockTablesCore L envR mR d lps formersAll p1 isRec A)))
Proof
  PURE_REWRITE_TAC [CL_Model_BlockTablesCore_def] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> rpt gen_tac >>
  DISCH_THEN strip_assume_tac >>
  rpt disch_tac >>
  `!n. IS_SOME (CL_Env_findQ envC n) ==> IS_SOME (CL_Env_findQ envR n)` by
    (gen_tac >> Cases_on `CL_Env_findQ envC n` >> simp [] >>
     qpat_assum `CL_Env_findQ envC n = SOME _`
       (fn eq => qpat_assum `!n c. CL_Env_findQ envC n = SOME c ==> _`
          (fn ext => simp [MATCH_MP (SPEC_ALL ext) eq]))) >>
  conj_tac >> rpt gen_tac >> disch_tac
  >- (qpat_assum `!c cvTb. oEL c formersAll = SOME cvTb ==> _` (qspecl_then [`c`, `cvTb`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      rpt conj_tac
      >- (irule CL_Model_FormerInEnv_of_ext >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          (qexistsl_tac [`envC`, `mC`] ORELSE qexistsl_tac [`mC`, `envC`]) >>
          asm_rewrite_tac [])
      >- (irule CL_Expr_constsResolve_of_find >>
          qexists_tac `envC` >> asm_rewrite_tac [])
      >- (`IS_SOME (CL_Env_findQ envC (cvTb:CL_ConstantVal).name)` by
            (qpat_assum `CL_Model_FormerInEnv L envC mC cvTb _`
               (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
             asm_rewrite_tac [IS_SOME_DEF]) >>
          `mR (cvTb:CL_ConstantVal).name = mC (cvTb:CL_ConstantVal).name` by
            (first_x_assum irule >> first_assum ACCEPT_TAC) >>
          asm_rewrite_tac [])
      >- (`CL_Verify_ConstsBound envC (cvTb:CL_ConstantVal).type` by
            (irule CL_Verify_constsBound_of_constsResolve >> first_assum ACCEPT_TAC) >>
          `!psi. CL_Verify_denote mR envR psi 0 (cvTb:CL_ConstantVal).type =
                 CL_Verify_denote mC envC psi 0 (cvTb:CL_ConstantVal).type` by
            (gen_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
          fs [CL_Model_FormerData_def]))
  >- (qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> _` (qspecl_then [`c`, `j`, `ctor`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      rpt conj_tac
      >- (first_x_assum irule >> first_assum ACCEPT_TAC)
      >- first_assum ACCEPT_TAC
      >- (irule CL_Expr_constsResolve_of_find >>
          qexists_tac `envC` >> asm_rewrite_tac [])
      >- (`CL_Verify_ConstsBound envC (FST ctor:CL_ConstantVal).type` by
            (irule CL_Verify_constsBound_of_constsResolve >> first_assum ACCEPT_TAC) >>
          `!psi. CL_Verify_denote mR envR psi 0 (FST ctor:CL_ConstantVal).type =
                 CL_Verify_denote mC envC psi 0 (FST ctor:CL_ConstantVal).type` by
            (gen_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
          asm_rewrite_tac [])
      >- (`IS_SOME (CL_Env_findQ envC (FST ctor:CL_ConstantVal).name)` by
            asm_rewrite_tac [IS_SOME_DEF] >>
          `mR (FST ctor:CL_ConstantVal).name = mC (FST ctor:CL_ConstantVal).name` by
            (first_x_assum irule >> first_assum ACCEPT_TAC) >>
          asm_rewrite_tac []))
QED
