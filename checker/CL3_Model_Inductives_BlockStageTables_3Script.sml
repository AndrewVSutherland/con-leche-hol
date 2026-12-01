Theory CL3_Model_Inductives_BlockStageTables_3
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Level CLT_Term_Syntax CLT_Verify_Denote
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_BlockTail CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit
  CLT3_Kernel_Inductives_BlockInstall CLT_Term_Subst CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
  CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14
  CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17
  CL3_SetModel_TaggedSum_1 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_4 CL3_Model_Inductives_FixKit_5
  CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
  CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11
  CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14
  CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17
  CL3_Model_Inductives_FixKit_18 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Kernel_Inductives_StructParts_1 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
  CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
  CL3_Model_Inductives_SumKit_9 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Kernel_Inductives_StructInstall_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_Install_1
  CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Model_Inductives_BlockStageTables_1 CL3_Model_Inductives_BlockStageTables_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stageTable_cover[local]:
  CL_SetTheory L /\
  CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) /\
  env' = <| consts := env.consts; tables := t :: env.tables |> /\
  CL_Env_findTableQ env t.structName = NONE /\
  CL_Model_EnvModel L env' (FST mk) /\ CL_Model_EnvModelM L env' (FST mk) (SND mk) /\
  FST mk = FST mp /\ SND mk = SND mp ==>
  CL_Model_CoverRel L env env' (FST mp) (FST mk) /\
  (CL_Model_LfpCover L env (SND mp) ex ==> CL_Model_LfpCover L env' (SND mk) ex)
Proof
  gvs [] >> rpt strip_tac
  >- (simp [CL_Model_CoverRel_def, CL_Env_findQ_def] >>
      rpt strip_tac >> irule CL_Model_denote_pushTable_mono >> simp []) >>
  metis_tac [CL_Model_LfpCover_pushTable]
QED

Theorem stageTable_structCtor[local]:
  CL_MemberShape_structCtorQ ms = SOME ctor ==> ms.ctors = [ctor] /\ ms.nIdx = 0
Proof
  simp [CL_MemberShape_structCtorQ_def] >> Cases_on `ms.ctors` >> simp [] >>
  Cases_on `t` >> simp [] >> rw [] >> fs []
QED

Theorem stageTable_fss[local]:
  d.ctorsM i = [ctor] ==> CL_Model_BlockData_Fss d i psi = [DROP d.nP (d.dsF i 0 psi)]
Proof
  strip_tac >>
  `LENGTH (CL_Model_BlockData_Fss d i psi) = 1` by
    simp [CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def,
          CL_Model_fssOfR_length, CL_Model_fixCtorDataList_length] >>
  `CL_List_getD (CL_Model_BlockData_Fss d i psi) 0 [] = DROP d.nP (d.dsF i 0 psi)` by
    (simp [CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def] >>
     irule CL_Model_fssOfR_fixCtorDataList_getD >> simp [oEL_def]) >>
  Cases_on `CL_Model_BlockData_Fss d i psi` >> fs [] >>
  Cases_on `t` >> fs [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.stageBlockTables  Model_Inductives_BlockStageTables.lean:182 *)
Theorem CL_Model_stageBlockTables:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (q:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (envI:CL_Env) (sortsOf:num -> CL_Level list).
       CL_Model_BlockNamesOk d formersAll ==>
       CL_Model_BlockTablesStage L FF d lps formersAll p1 isRec A envI sortsOf ==>
       CL_BlockShape_lps q = lps ==>
       q.nP = d.nP ==>
       (!(E:CL_Env) (ex:CL_Name list) (l:CL_MemberShape list) (Q:CL_ProjTable list) (i:num) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          (!(c:num) (e:CL_MemberShape).
             oEL c l = SOME e ==>
             i + c < d.k /\
             e.cvT.name = CL_Model_BlockData_memberName d (i + c) /\
             e.declared.name = e.cvT.name /\
             e.nIdx = CL_Model_BlockData_nIdxAt d (i + c) /\
             e.ctors = d.ctorsM (i + c)) ==>
          ALL_DISTINCT (MAP (\(x:CL_MemberShape). x.cvT.name) l) ==>
          (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ E n = SOME ci ==> CL_Env_findQ env n = SOME ci) ==>
          CL_blockTables q l = SOME Q ==>
          (!(t:CL_ProjTable).
             MEM t Q ==>
             CL_checkStructProjTable_CheckM t E = CL_Except_ok () /\
             CL_Env_findTableQ env t.structName = NONE) ==>
          CL_Model_BlockTablesCore L env (FST mp) d lps formersAll p1 isRec A ==>
          CL_Model_CoverTo L env mp ex (CL_Env_pushDelta env [] Q) ex))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> rpt gen_tac >>
  MAP_EVERY Q.ID_SPEC_TAC [`mp`, `env`, `i`, `Q`, `l`] >>
  Induct_on `l` >> simp []
  >- (simp [CL_blockTables_def] >> rpt strip_tac >>
      `CL_Env_pushDelta env [] [] = env` by
        (simp [CL_Env_pushDelta_def, CL_Env_component_equality]) >>
      gvs [] >> metis_tac [CL_Model_CoverTo_refl]) >>
  rpt gen_tac >> rpt strip_tac >>
  qmatch_asmsub_rename_tac `CL_blockTables q (ms :: rest) = SOME Q` >>
  qpat_x_assum `!c e. oEL c (ms :: rest) = SOME e ==> _` (fn th =>
     strip_assume_tac (SIMP_RULE (srw_ss()) [oEL_def] (Q.SPECL [`0`, `ms`] th)) >>
     ASSUME_TAC th) >>
  `!c e. oEL c rest = SOME e ==> SUC i + c < d.k /\
      e.cvT.name = CL_Model_BlockData_memberName d (SUC i + c) /\
      e.declared.name = e.cvT.name /\ e.nIdx = CL_Model_BlockData_nIdxAt d (SUC i + c) /\
      e.ctors = d.ctorsM (SUC i + c)` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `!c e. oEL c (ms :: rest) = SOME e ==> _` (qspecl_then [`SUC c`, `e`] mp_tac) >>
     simp [oEL_def, ADD_CLAUSES, ADD_COMM]) >>
  Cases_on `CL_MemberShape_structCtorQ ms`
  >- (imp_res_tac CL_blockTables_cons_none >>
      first_x_assum (qspecl_then [`Q`, `SUC i`, `env`, `mp`] mp_tac) >> fs [ADD_COMM] >> metis_tac []) >>
  rename1 `CL_MemberShape_structCtorQ ms = SOME ctor` >>
  drule_then strip_assume_tac CL_blockTables_cons_some
  >> first_x_assum (qspecl_then [`q`, `rest`] (drule_then strip_assume_tac)) >>
  drule_then strip_assume_tac stageTable_structCtor >>
  `d.ctorsM i = [ctor]` by metis_tac [] >>
  `CL_Model_BlockData_nIdxAt d i = 0` by metis_tac [] >>
  `oEL 0 (d.ctorsM i) = SOME ctor` by simp [oEL_def] >>
  qpat_x_assum `CL_Model_BlockNamesOk _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockNamesOk_def]) >>
  `?cvTb. oEL i formersAll = SOME cvTb` by (simp [oEL_THM] >> metis_tac []) >>
  `CL_Model_BlockData_memberName d i = cvTb.name` by metis_tac [] >>
  `ms.declared.name = cvTb.name` by metis_tac [] >>
  qpat_x_assum `Q = _` SUBST_ALL_TAC >>
  qpat_x_assum `CL_Model_BlockTablesCore _ _ _ _ _ _ _ _ _` (fn th =>
     let val [a,b] = CONJUNCTS (REWRITE_RULE [CL_Model_BlockTablesCore_def] th) in
       ASSUME_TAC th >>
       qpat_x_assum `oEL i formersAll = SOME cvTb` (fn h =>
         ASSUME_TAC h >> strip_assume_tac (MP (Q.SPECL [`i`,`cvTb`] a) h)) >>
       qpat_x_assum `oEL 0 (d.ctorsM i) = SOME ctor` (fn h =>
         ASSUME_TAC h >> strip_assume_tac (MP (Q.SPECL [`i`,`0`,`ctor`] b) h))
     end) >>
  qpat_x_assum `CL_Model_FormerInEnv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
  qpat_x_assum `CL_Model_BlockTablesStage _ _ _ _ _ _ _ _ _ _`
     (strip_assume_tac o REWRITE_RULE [CL_Model_BlockTablesStage_def, CL_Model_BlockCtorsStage_def]) >>
  qabbrev_tac `tbl0 = (<| structName := ms.declared.name; levelParams := CL_BlockShape_lps q;
              numParams := q.nP; ctor := (FST ctor).name; numFields := SND ctor; bodies := bodies |> : CL_ProjTable)` >>
  `tbl0 = <| structName := cvTb.name; levelParams := lps; numParams := d.nP;
              ctor := (FST ctor).name; numFields := SND ctor; bodies := bodies |>` by
    simp [Abbr `tbl0`] >>
  `CL_Env_findTableQ env tbl0.structName = NONE /\ CL_checkStructProjTable_CheckM tbl0 E = CL_Except_ok ()` by
    (qpat_x_assum `!t. MEM t (tbl0 :: Qr) ==> _` (qspec_then `tbl0` mp_tac) >> simp []) >>
  `CL_checkStructProjTable_CheckM tbl0 env = CL_Except_ok ()` by
    (qspecl_then [`E`, `env`, `tbl0`] mp_tac CL_checkStructProjTable_mono >> fs []) >>
  `!psi. LENGTH (d.ppsM i psi) = d.nP` by metis_tac [CL_Model_FormerData_def, ADD_0] >>
  `d.isProp ==> !s. CL_formerResSort cvS.type = SOME s ==> CL_Level_isAlwaysZero s` by
    (disch_tac >>
     qpat_x_assum `d.isProp ==> !m cv. _` (fn h =>
       qpat_x_assum `d.isProp` (fn hp =>
         mp_tac (Q.SPECL [`i`, `cvTb`] (MP h hp)))) >>
     simp [] >> disch_tac >>
     qpat_x_assum `CL_Model_FormerDeclared _ _ _ _ _`
       (strip_assume_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_FormerDeclared_def]) >>
     rpt strip_tac >> gvs [CL_formerDefHeaded_def]) >>
  `~MEM cvTb.name CL_reservedBasisNames /\
   ~MEM (CL_Name_str cvTb.name (CL_Str "rec")) CL_reservedBasisNames` by
    (qpat_x_assum `CL_Model_BlockData_memberName d i = cvTb.name` (fn hn =>
       conj_tac >-
         (qpat_x_assum `!m. m < d.k ==> ~MEM (CL_Model_BlockData_memberName d m) _`
           (qspec_then `i` (mp_tac o REWRITE_RULE [hn])) >> simp []) >>
       qpat_x_assum `!m. m < d.k ==> ~MEM (CL_Name_str (CL_Model_BlockData_memberName d m) _) _`
           (qspec_then `i` (mp_tac o REWRITE_RULE [hn])) >> simp [])) >>
  `?mp'. (CL_Model_EnvModel L <| consts := env.consts; tables := tbl0 :: env.tables |> (FST mp') /\
          CL_Model_EnvModelM L <| consts := env.consts; tables := tbl0 :: env.tables |> (FST mp') (SND mp')) /\
          FST mp' = FST mp` by
    (qpat_x_assum `CL_SetTheory L` (fn h =>
      mp_tac (MP (Q.SPECL [`env`, `L`] CL_Model_stageFixTable) h)) >>
     disch_then (qspec_then `mp` mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspecl_then [`cvTb.name`, `lps`, `d.nP`, `d.resSort`, `d.isProp`, `cvS`,
       `cvTb`, `FST ctor`, `SND ctor`, `CL_Model_BlockData_memberName d i`, `sortsOf i`, `bodies`,
       `CL_blockCapsAt p1 i isRec`] mp_tac) >>
     CONV_TAC (LAND_CONV (REWRITE_CONV [AND_IMP_INTRO])) >>
     impl_tac >- (
       rpt conj_tac >> gvs [ADD_COMM] >>
       TRY (qpat_x_assum `!m c. _ ==> _ ==> ~MEM (FST c).name _`
              (qspecl_then [`i`, `ctor`] mp_tac) >> simp [] >> NO_TAC) >>
       TRY (qpat_x_assum `!m c. _ ==> _ ==> IS_SOME (CL_Expr_stripPis _ _)`
              (qspecl_then [`i`, `ctor`] mp_tac) >> simp [ADD_COMM] >> NO_TAC) >>
       qpat_x_assum `!m cv. _ ==> _ ==> (cv:CL_ConstantVal).levelParams = _`
         (qspecl_then [`i`, `cvTb`] mp_tac) >> simp []) >>
     disch_then (qspecl_then [`d.ppsM i`, `d.dsF i 0`, `d.esF i 0`] mp_tac) >>
     CONV_TAC (LAND_CONV (REWRITE_CONV [AND_IMP_INTRO])) >>
     impl_tac >- (rpt conj_tac >> gvs [ADD_COMM, CL_Model_ctorBodyAVI_def]) >>
     disch_then (qspec_then `A i` mp_tac) >>
     CONV_TAC (LAND_CONV (REWRITE_CONV [AND_IMP_INTRO])) >>
     impl_tac >- (
       simp [GSYM CL_Model_BlockData_w_def] >>
       rpt conj_tac >> gvs [stageTable_fss, TAKE_LENGTH_ID_rwt] >>
       TRY (simp [CL_Semantics_blockTyG_def] >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac [] >> NO_TAC) >>
       qpat_x_assum `!m. m < d.k ==> !j c. oEL j (d.ctorsM m) = SOME c ==> (_ /\ _)`
         (qspec_then `i` mp_tac) >> simp [] >>
       disch_then (qspecl_then [`0`, `ctor`] mp_tac) >> simp [oEL_def, TAKE_LENGTH_ID_rwt]) >>
     disch_then (qx_choose_then `mp0` strip_assume_tac) >> qexists_tac `mp0` >> gvs []) >>
  qabbrev_tac `env' = <| consts := env.consts; tables := tbl0 :: env.tables |>` >>
  `?mk. (CL_Model_EnvModel L env' (FST mk) /\ CL_Model_EnvModelM L env' (FST mk) (SND mk)) /\
         FST mk = FST mp /\ SND mk = SND mp` by
     (qpat_x_assum `CL_SetTheory L` (fn h =>
        mp_tac (MP (Q.SPEC `L` CL_Model_EnvModelM_keepLfpOfTable) h)) >>
      disch_then (qspecl_then [`env`, `mp`] mp_tac) >> impl_tac >- simp [] >>
      disch_then (qspec_then `tbl0` mp_tac) >> impl_tac >- simp [] >>
      disch_then (qspec_then `mp'` mp_tac) >> simp [Abbr `env'`] >>
      disch_then (qx_choose_then `mk0` strip_assume_tac) >> qexists_tac `mk0` >> simp []) >>
  `CL_Model_BlockTablesCore L env' (FST mk) d lps formersAll p1 isRec A` by
     (qpat_x_assum `CL_SetTheory L` (fn h =>
        mp_tac (MP (Q.SPEC `L` CL_Model_BlockTablesCore_pushTable) h)) >>
      disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >> impl_tac >- simp [] >>
      disch_then (qspecl_then [`d`, `lps`, `formersAll`, `p1`, `isRec`, `A`] mp_tac) >> impl_tac >- simp [] >>
      disch_then (qspec_then `tbl0` mp_tac) >> impl_tac >- simp [] >>
      disch_then (qspec_then `FST mk` mp_tac) >> gvs [Abbr `env'`]) >>
  `CL_Model_CoverRel L env env' (FST mp) (FST mk) /\
     (CL_Model_LfpCover L env (SND mp) ex ==> CL_Model_LfpCover L env' (SND mk) ex)` by
     (qspecl_then [`L`, `env`, `env'`, `mp`, `mk`, `tbl0`, `ex`] mp_tac
        (Q.GENL [`L`, `env`, `env'`, `mp`, `mk`, `t`, `ex`] stageTable_cover) >>
      impl_tac >- (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >> simp [Abbr `env'`]) >>
      DISCH_THEN ACCEPT_TAC) >>
  `CL_Env_pushDelta env [] (tbl0 :: Qr) = CL_Env_pushDelta env' [] Qr` by
     simp [Abbr `env'`, CL_Env_pushDelta_def] >>
  `!t. MEM t Qr ==> tbl0.structName <> t.structName` by
     (rpt gen_tac >> strip_tac >>
      `?e. MEM e rest /\ t.structName = e.declared.name` by metis_tac [CL_blockTables_names] >>
      `?c. oEL c rest = SOME e` by metis_tac [MEM_EL, oEL_EQ_EL] >>
      `e.declared.name = e.cvT.name` by metis_tac [] >>
      `MEM e.cvT.name (MAP (\(x:CL_MemberShape). x.cvT.name) rest)` by (simp [MEM_MAP] >> qexists_tac `e` >> simp []) >>
      `tbl0.structName = ms.cvT.name` by simp [Abbr `tbl0`] >>
      metis_tac []) >>
  `!t. MEM t Qr ==> CL_checkStructProjTable_CheckM t E = CL_Except_ok () /\ CL_Env_findTableQ env' t.structName = NONE` by
     (rpt strip_tac >> fs [Abbr `env'`] >> metis_tac [CL_Model_findTableQ_cons_ne, MEM]) >>
  `!n ci. CL_Env_findQ E n = SOME ci ==> CL_Env_findQ env' n = SOME ci` by
     fs [Abbr `env'`, CL_Env_findQ_def] >>
  `CL_Model_CoverTo L env' mk ex (CL_Env_pushDelta env' [] Qr) ex` by
     (first_x_assum (qspecl_then [`Qr`, `SUC i`, `env'`, `mk`] mp_tac) >> fs [ADD_COMM] >> metis_tac []) >>
  qpat_x_assum `CL_Model_CoverTo L env' mk _ _ _`
      (qx_choose_then `mf` strip_assume_tac o PURE_REWRITE_RULE [CL_Model_CoverTo_def]) >>
  PURE_REWRITE_TAC [CL_Model_CoverTo_def] >> qexists_tac `mf` >>
  metis_tac [CL_Model_CoverRel_trans]
QED
