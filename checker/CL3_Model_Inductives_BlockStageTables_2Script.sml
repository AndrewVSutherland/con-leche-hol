Theory CL3_Model_Inductives_BlockStageTables_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Basis_Names
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Univ CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL_Kernel_Name_1 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Install_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_Inductives_BlockStageTables_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockTablesCore  Model_Inductives_BlockStageTables.lean:98 *)
Definition CL_Model_BlockTablesCore_def:
  (CL_Model_BlockTablesCore : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> CL_ConstantVal list -> CL_BlockShape -> bool -> (num -> (CL_Name -> num) -> CL_Term_Term) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (formersAll:CL_ConstantVal list)
    (p1:CL_BlockShape)
    (isRec:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term) <=>
    (!(c:num) (cvTb:CL_ConstantVal).
       oEL c formersAll = SOME cvTb ==>
       CL_Model_FormerInEnv L env m' cvTb (CL_blockCapsAt p1 c isRec) /\
       CL_Expr_constsResolve env cvTb.type /\
       (!(psi:CL_Name -> num). m' cvTb.name psi = A c psi) /\
       CL_Model_FormerData L env m' cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort (d.ppsM c)) /\
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM c) = SOME ctor ==>
       CL_Env_findQ env (FST ctor).name =
         SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)) /\
       (FST ctor).levelParams = lps /\
       CL_Expr_constsResolve env (FST ctor).type /\
       (!(psi:CL_Name -> num).
          CL_Verify_denote m' env psi 0 (FST ctor).type =
            SOME
              (CL_Semantics_mkPisAV (d.dsF c j psi)
                 (CL_Term_Term_mkAppN (A c psi) (CL_Model_paramBvars d.nP (SND ctor) ++ d.esF c j psi)))) /\
       (!(psi:CL_Name -> num).
          m' (FST ctor).name psi =
            CL_Semantics_sumMkAV (CL_Model_BlockData_w d psi) j (d.dsF c j psi) (DROP d.nP (d.dsF c j psi))
              (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi))))
End

(* Lean: ConLeche.Model.blockTablesCore_of  Model_Inductives_BlockStageTables.lean:121 *)
Theorem CL_Model_blockTablesCore_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m' ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formersAll ==>
          CL_Model_BlockCtorsCore L env m' d lps formersAll p1 isRec A d.k ==>
          CL_Model_BlockTablesCore L env m' d lps formersAll p1 isRec A))
Proof
  PURE_REWRITE_TAC [CL_Model_BlockTablesCore_def, CL_Model_BlockCtorsCore_def,
                    CL_Model_BlockNamesOk_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  `c < LENGTH formersAll` by metis_tac [] >>
  `?cvTb. oEL c formersAll = SOME cvTb` by simp [oEL_THM] >>
  `CL_Model_BlockData_memberName d c = (cvTb:CL_ConstantVal).name` by metis_tac [] >>
  qpat_x_assum `!c cv. _ ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _`
    (qspecl_then [`c`, `cvTb`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!c j ctor. _ ==> CL_Expr_constsResolve _ _ /\ _`
    (qspecl_then [`c`, `j`, `ctor`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!c. c < _ ==> _` (qspecl_then [`c`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`j`, `ctor`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorDataI_def]) >>
  qpat_x_assum `CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def, CL_Model_ctorBodyAVI_def]) >>
  fs []
QED

(* Lean: ConLeche.Model.BlockTablesCore.pushTable  Model_Inductives_BlockStageTables.lean:145 *)
Theorem CL_Model_BlockTablesCore_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m' ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockTablesCore L env m' d lps formersAll p1 isRec A ==>
          (!(tbl:CL_ProjTable).
             CL_Env_findTableQ env tbl.structName = NONE ==>
             (!(mC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := env.consts ; tables := (tbl :: env.tables) |> mC ==>
                mC = m' ==>
                CL_Model_BlockTablesCore L <| consts := env.consts ; tables := (tbl :: env.tables) |> mC d
                  lps
                  formersAll
                  p1
                  isRec
                  A))))
Proof
  PURE_REWRITE_TAC [CL_Model_BlockTablesCore_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qpat_x_assum `mC = m'` SUBST_ALL_TAC >>
  `!n. CL_Env_findQ <| consts := env.consts; tables := tbl :: env.tables |> n =
       CL_Env_findQ env n` by simp [CL_Env_findQ_def] >>
  `!e. CL_Expr_constsResolve env e ==>
       CL_Expr_constsResolve <| consts := env.consts; tables := tbl :: env.tables |> e` by
    (match_mp_tac (Q.SPECL [`env`, `<| consts := env.consts; tables := tbl :: env.tables |>`]
                        CL_Expr_constsResolve_of_find) >> simp []) >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      qpat_x_assum `!c cv. _ ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _`
        (qspecl_then [`c`, `cvTb`] mp_tac) >> simp [] >> strip_tac >>
      conj_tac
      >- (PURE_REWRITE_TAC [CL_Model_FormerInEnv_def] >>
          qpat_x_assum `CL_Model_FormerInEnv _ _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
          qexists_tac `cvS` >> simp [] >>
          metis_tac [CL_Model_FormerDeclared_pushTable]) >>
      simp [] >>
      metis_tac [CL_Model_FormerData_pushTable, CL_Verify_constsBound_of_constsResolve]) >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `!c j ctor. _ ==> CL_Env_findQ _ _ = _ /\ _`
    (qspecl_then [`c`, `j`, `ctor`] mp_tac) >> simp [] >> strip_tac >>
  simp [] >> gen_tac >>
  qspecl_then [`env`, `m'`, `tbl`] mp_tac CL_Model_denote_pushTable_mono >>
  simp [] >>
  metis_tac [CL_Verify_constsBound_of_constsResolve]
QED

(* Lean: ConLeche.Model.findTable?_cons_ne  Model_Inductives_BlockStageTables.lean:172 *)
Theorem CL_Model_findTableQ_cons_ne:
  !(env:CL_Env) (t:CL_ProjTable) (TT:CL_Name).
    t.structName <> TT ==>
    CL_Env_findTableQ <| consts := env.consts ; tables := (t :: env.tables) |> TT = CL_Env_findTableQ env TT
Proof
  rw [CL_Env_findTableQ_def, CL_Env_findQ_def, FIND_thm]
QED
