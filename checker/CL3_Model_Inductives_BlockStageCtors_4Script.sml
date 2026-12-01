Theory CL3_Model_Inductives_BlockStageCtors_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Semantics_Sat CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5
  CL3_SetModel_Access_6 CL3_SetModel_Access_7 CL3_SetModel_Access_8 CL3_SetModel_Access_9
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stageBlockCtors  Model_Inductives_BlockStageCtors.lean:397 *)
Theorem CL_Model_stageBlockCtors:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (envI:CL_Env) (memberCtors:(CL_Name # (CL_ConstantVal # num) list) list).
       CL_Model_BlockNamesOk d formersAll ==>
       LENGTH formersAll = d.k ==>
       CL_Model_BlockCtorsStage L FF d lps formersAll p1 isRec A envI ==>
       LENGTH memberCtors = d.k ==>
       (!(c:num).
          c < LENGTH memberCtors ==>
          oEL c memberCtors = SOME (CL_Model_BlockData_memberName d c, d.ctorsM c)) ==>
       (!(rest:(CL_Name # (CL_ConstantVal # num) list) list) (i:num) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          (!(c:num). oEL c rest = oEL (i + c) memberCtors) ==>
          i + LENGTH rest = LENGTH memberCtors ==>
          CL_Model_BlockCtorsCore L env (FST mp) d lps formersAll p1 isRec A i ==>
          (!(c:num).
             i <= c ==>
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ env (FST ctor).name = NONE)) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L (CL_consBlockCtors d.nP rest env) (FST mp') /\
              CL_Model_EnvModelM L (CL_consBlockCtors d.nP rest env) (FST mp') (SND mp')) /\
             CL_Model_BlockCtorsCore L (CL_consBlockCtors d.nP rest env) (FST mp') d lps formersAll p1 isRec
               A
               d.k /\
             (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mp' n = FST mp n))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  Induct_on `rest`
  >- (rpt strip_tac >> fs [] >>
      qexists_tac `mp` >> simp [CL_consBlockCtors_def] >> metis_tac []) >>
  rpt strip_tac >>
  `i < LENGTH memberCtors` by (fs [] >> decide_tac) >>
  `i < d.k` by metis_tac [] >>
  `h = (CL_Model_BlockData_memberName d i, d.ctorsM i)` by
    (qpat_x_assum `!c. oEL c (h::rest) = _`
       (qspec_then `0` mp_tac) >>
     simp [oEL_def] >> metis_tac [optionTheory.SOME_11]) >>
  qpat_x_assum `h = _` SUBST_ALL_TAC >>
  `?cvTa. oEL i formersAll = SOME cvTa` by
    (simp [oEL_EQ_EL] >> metis_tac []) >>
  drule_then
    (qspecl_then [`FF`,`d`,`lps`,`formersAll`,`p1`,`isRec`,`A`,`envI`,
                  `env`,`i`,`cvTa`] mp_tac)
    CL_Model_stageBlockCtorsAt >>
  disch_then (qspec_then `mp` mp_tac) >>
  impl_tac >- (simp [] >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choose_then `mpNext` strip_assume_tac) >>
  qabbrev_tac `envNext = CL_consSumCtors d.nP (CL_Model_BlockData_memberName d i) (d.ctorsM i) env` >>
  `!c. oEL c rest = oEL (i + 1 + c) memberCtors` by
    (gen_tac >> `i + SUC c = i + 1 + c` by decide_tac >>
     qpat_x_assum `!c. oEL c (_::rest) = _`
        (qspec_then `SUC c` mp_tac) >>
     simp [oEL_def]) >>
  `i + 1 + LENGTH rest = LENGTH memberCtors` by
    (fs [] >> decide_tac) >>
  qpat_x_assum `!i env mp. _ ==> _`
     (qspecl_then [`i + 1`,`envNext`,`mpNext`] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choose_then `mpFinal` strip_assume_tac) >>
  simp [CL_consBlockCtors_def] >>
  qpat_x_assum `Abbrev (envNext = _)`
    (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >>
              ASSUME_TAC th) >>
  qexists_tac `mpFinal` >>
  simp [] >>
  rpt strip_tac >>
  `IS_SOME (CL_Env_findQ envNext n)` by
    (Cases_on `CL_Env_findQ envNext n` >> gs [Abbr`envNext`] >>
     metis_tac [CL_consSumCtors_findQ_none, optionTheory.IS_SOME_DEF]) >>
  metis_tac []
QED
