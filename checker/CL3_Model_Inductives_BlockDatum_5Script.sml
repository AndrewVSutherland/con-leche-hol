Theory CL3_Model_Inductives_BlockDatum_5
Ancestors
  CLT_Prelude CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CL_Verify_Denote_Pinned_1 CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_SetTheory_Derive_LfpTuple CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit
  CLT3_Kernel_Inductives_BlockInstall CLT_Term_Subst CLT_Semantics_Sat CLT_SetTheory_Core CL_Verify_EnvWF_1
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL_Verify_Level_1 CLT_SetTheory_Derive_Tg
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18 CL3_Verify_PropWhen_1
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockHoleGrade_1
  CL3_Model_Inductives_BlockHoleGrade_2 CL3_Model_Inductives_BlockHoleGrade_3
  CL3_Model_Inductives_BlockHoleGrade_4 CL3_Model_Inductives_BlockHoleGrade_5
  CL3_Model_Inductives_BlockHoleGrade_6 CL3_Model_Inductives_BlockHoleGrade_7
  CL3_Model_Inductives_BlockHoleGrade_8 CL3_Model_Inductives_BlockHoleGrade_9
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_SetModel_TaggedSum_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_BlockCaps_1 CL3_Semantics_Inductives_BlockConsFind_1 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Reading_LpDefF_1
  CL3_Model_Reading_LpDefF_2 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2 CL3_Verify_Inductives_NfMemberFree_3
  CL3_Verify_Inductives_NfMemberFree_4 CL3_Verify_Inductives_NfMemberFree_5
  CL3_Verify_Inductives_NfMemberFree_6 CL3_Verify_Inductives_NfMemberFree_7
  CL3_Verify_Inductives_NfMemberFree_8 CL3_Model_Inductives_BlockHoleFold_1
  CL3_Model_Inductives_BlockHoleFold_2 CL3_Model_Inductives_BlockHoleFold_3
  CL3_Model_Inductives_BlockHoleFold_4 CL3_Model_Inductives_BlockHoleFold_5
  CL3_Model_Inductives_BlockHoleFold_6 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Inductives_BlockLfpHoles_1
  CL3_Model_Inductives_BlockLfpHoles_2 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
  CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
  CL3_Model_Inductives_SumKit_9 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_BlockPosRun_1
  CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4
  CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_IndPointKit_1
  CL3_Model_Inductives_BlockAccRunCont_1 CL3_Model_Inductives_BlockAccRunCont_2
  CL3_Model_Inductives_BlockAccRunCont_3 CL3_Kernel_CheckerBase_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_BlockStageTables_1
  CL3_Model_Inductives_BlockStageTables_2 CL3_Model_Inductives_BlockStageTables_3
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
  CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockDatum_mem_oEL:
  !(x:'a) l. MEM x l <=> ?n. oEL n l = SOME x
Proof
  simp [MEM_EL, oEL_EQ_EL] >> metis_tac []
QED

Theorem blockDatum_ctor_mem:
  !(q:CL_BlockShape) m c.
    m < CL_BlockShape_k q /\
    MEM c (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors ==>
    MEM c (CL_BlockShape_allCtors q)
Proof
  rw [CL_BlockShape_allCtors_def,MEM_FLAT] >>
  qexists_tac `(CL_List_getD q.members m CL_instInhabitedMemberShape).ctors` >>
  simp [MEM_MAP] >>
  qexists_tac `CL_List_getD q.members m CL_instInhabitedMemberShape` >>
  simp [] >> irule CL_Model_getD_mem >> fs [CL_BlockShape_k_def]
QED

Theorem blockDatum_ctor_facts:
  !envI q FF sortsss cvTa m.
    CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
    (!c. MEM c (CL_BlockShape_allCtors q) ==>
       (FST c).levelParams = CL_BlockShape_lps q /\
       ~MEM (FST c).name CL_reservedBasisNames) ==>
    m < CL_BlockShape_k q ==> oEL m (CL_BlockShape_formers q) = SOME cvTa ==>
    (LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) m []) = LENGTH (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors /\
     LENGTH (CL_List_getD sortsss m []) = LENGTH (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors) /\
    (!(j:num) (ctor:CL_ConstantVal # num).
       oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
       (?(c:CL_ConstantVal # num) (sorts:CL_Level list).
          oEL j (CL_List_getD q.members m CL_instInhabitedMemberShape).ctors = SOME c /\
          (FST ctor).name = (FST c).name /\
          SND ctor = SND c /\
          (FST ctor).levelParams = CL_BlockShape_lps q /\
          CL_Env_findQ envI (FST ctor).name = NONE /\
          CL_Expr_constsResolve envI (FST ctor).type /\
          ~MEM (FST ctor).name CL_reservedBasisNames /\
          oEL j (CL_List_getD sortsss m []) = SOME sorts /\
          IS_SOME (CL_Expr_stripPis (q.nP + SND ctor) (FST ctor).type) /\
          (~CL_Expr_hasFvar (FST ctor).type /\
           (?(stype:CL_Expr).
              CL_inferTypeCore CL_CheckMode_verified F envI FF 0 (FST ctor).type = CL_Except_ok stype)) /\
          CL_SumCtorRun CL_CheckMode_verified FF envI envI cvTa.name (CL_BlockShape_lps q) q.nP
            (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
            q.resSort
            q.isProp
            q.large
            (FST c)
            (SND ctor)
            cvTa
            (FST ctor)
            sorts))
Proof
  rpt gen_tac >> rpt disch_tac >>
  irule CL_Model_blockCtorFacts_of >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM c (CL_BlockShape_allCtors q)` by (irule blockDatum_ctor_mem >> qexists_tac `m` >> simp []) >>
      res_tac) >>
  irule CL_Model_blockCtorRuns_of >> simp []
QED

(* A canonical crest determines the result indices across the two carriers. *)
Theorem blockDatum_resultIndices_agree:
  !mD mR env names A depth psi abD abR b isD isR.
    (!n. ~MEM n names ==> mD n = mR n) ==>
    ~CL_Expr_nestOcc names 0 0 A ==>
    (CL_natLitSupported env ==> ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) ==>
    (CL_strLitSupported env ==>
      ~MEM CL_stringOfListName names /\ ~MEM CL_listNilName names /\
      ~MEM CL_listConsName names /\ ~MEM CL_charName names /\ ~MEM CL_charOfNatName names) ==>
    LENGTH abD = LENGTH abR ==> LENGTH isD = LENGTH isR ==>
    CL_Verify_denote mD env psi depth A =
      SOME (CL_Semantics_mkPisAV abD (CL_Term_Term_mkAppN b isD)) ==>
    CL_Verify_denote mR env psi depth A =
      SOME (CL_Semantics_mkPisAV abR (CL_Term_Term_mkAppN b isR)) ==>
    isD = isR
Proof
  rpt gen_tac >> rpt disch_tac >>
  `CL_Verify_denote mD env psi depth A = CL_Verify_denote mR env psi depth A` by
    (qspecl_then [`mD`,`mR`,`env`,`names`,`A`] mp_tac CL_Model_canonCrest_read_agree >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`psi`,`depth`] ACCEPT_TAC)) >>
  `CL_Semantics_mkPisAV abD (CL_Term_Term_mkAppN b isD) =
   CL_Semantics_mkPisAV abR (CL_Term_Term_mkAppN b isR)` by metis_tac [SOME_11] >>
  drule_all_then assume_tac CL_Model_mkPisAV_inj >>
  qspecl_then [`isD`,`isR`,`b`,`b`] mp_tac CL_Term_Term_mkAppN_inj >> fs []
QED

(* The empty-chain pass, retaining the evidence about the original formers. *)
Theorem blockDatum_dummy:
  !(L:'V CL_SetTheory_ops) env mp FF p0 isRec q envI.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
    CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 isRec =
      CL_Except_ok (envI, q) ==>
    (!ms. MEM ms p0.members ==> ms.cvT.levelParams = CL_BlockShape_lps p0) ==>
    (!ms. MEM ms p0.members ==> CL_MemberAt FF env p0.nP ms) ==>
    (!ms. MEM ms p0.members ==> ~MEM ms.cvT.name CL_reservedBasisNames) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
          (?(ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (sOf:num -> CL_Level) (mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_BlockFormerFacts L env (FST mp) q (MAP (\(x:CL_MemberShape). x.declared) p0.members)
               (CL_BlockShape_formers q) ppsOf sOf /\
             (CL_Model_EnvModel L envI (FST mp') /\ CL_Model_EnvModelM L envI (FST mp') (SND mp')) /\
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
                CL_Model_FormerData L envI (FST mp') cvTa (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) j 0)
                  q.resSort
                  (ppsOf j)) /\
             (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                oEL j (MAP (\(x:CL_MemberShape). x.declared) p0.members) = SOME cvS ==>
                oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
                CL_Model_FormerDeclared L envI (FST mp') cvS cvTa) /\
             (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                oEL j (MAP (\(x:CL_MemberShape). x.declared) p0.members) = SOME cvS ==>
                oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
                CL_Env_findQ envI cvTa.name = SOME (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt q j isRec)) /\
                (!(psi:CL_Name -> num).
                   FST mp' cvTa.name psi =
                     CL_Semantics_sumTyAV (CL_Level_eval psi q.resSort) (ppsOf j psi) [])) /\
             (!(n:CL_Name).
                (!(cvTb:CL_ConstantVal). MEM cvTb (CL_BlockShape_formers q) ==> n <> cvTb.name) ==> FST mp' n = FST mp n))
Proof
  rpt gen_tac >> rpt disch_tac >>
  `?ppsOf sOf. CL_Model_BlockFormerFacts L env (FST mp) q
     (MAP (\(x:CL_MemberShape). x.declared) p0.members) (CL_BlockShape_formers q) ppsOf sOf` by
    (qspecl_then [`L`] mp_tac CL_Model_blockFormerFacts_of >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`FF`,`env`,`envI`,`p0`,`isRec`,`q`,`mp`] mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >> simp []) >>
  `!ms. MEM ms p0.members ==> CL_MemberDeclaredWF env ms` by
    metis_tac [CL_MemberAt_declaredWF] >>
  qexistsl_tac [`ppsOf`,`sOf`] >>
  qspec_then `L` mp_tac CL_Model_blockDummyPass >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`,`p0`,`isRec`,`CL_BlockShape_formers q`,`q`,`envI`,`ppsOf`,`sOf`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `mpD` strip_assume_tac) >> qexists_tac `mpD` >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val IMPS = rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt conj_tac >> first_assum ACCEPT_TAC) ORELSE (rpt strip_tac >> res_tac >> NO_TAC)));
val ABB = fn q => qpat_x_assum q (assume_tac o ONCE_REWRITE_RULE[GSYM markerTheory.Abbrev_def]);
val HF = fn tac => qpat_assum `!cvTa m. m < CL_BlockShape_k q ==> oEL m (CL_BlockShape_formers q) = SOME cvTa ==> _` tac;
val CVOF = qpat_assum `!t. t < CL_BlockShape_k q ==> ?cvTb. _` drule >> strip_tac;
val IMPS0 = rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt conj_tac >> first_assum ACCEPT_TAC)));

Theorem bff_ofDcl:
  !L env m q dcl formers ppsOf sOf. CL_Model_BlockFormerFacts L env m q dcl formers ppsOf sOf ==> !cvS. MEM cvS dcl ==> ?cvTb. MEM cvTb formers /\ cvS.name = cvTb.name
Proof
  rw[CL_Model_BlockFormerFacts_def, blockDatum_mem_oEL] >>
  `?cvTb. oEL n formers = SOME cvTb` by (fs[oEL_THM] >> rfs[]) >>
  qexists_tac `cvTb` >> conj_tac >- metis_tac[] >> res_tac >> fs[CL_Model_FormerDeclared_def]
QED

Theorem bff_dclOf:
  !L env m q dcl formers ppsOf sOf. CL_Model_BlockFormerFacts L env m q dcl formers ppsOf sOf ==> !j cvTb. oEL j formers = SOME cvTb ==> ?cvS. oEL j dcl = SOME cvS /\ cvS.name = cvTb.name
Proof
  rw[CL_Model_BlockFormerFacts_def] >>
  `?cvS. oEL j dcl = SOME cvS` by (fs[oEL_THM] >> rfs[]) >>
  qexists_tac `cvS` >> res_tac >> fs[CL_Model_FormerDeclared_def]
QED

Theorem blockDatum_pickOf:
  !(L:'V CL_SetTheory_ops) FF envI q sortsss mpX isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
    (!c. MEM c (CL_BlockShape_allCtors q) ==>
       (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!j cvTb. oEL j (CL_BlockShape_formers q) = SOME cvTb ==>
       cvTb.name = CL_List_getD (CL_BlockShape_memberNames q) j CL_Name_anonymous) ==>
    (!j cvTb. oEL j (CL_BlockShape_formers q) = SOME cvTb ==> cvTb.levelParams = CL_BlockShape_lps q) ==>
    (!j cvTb. oEL j (CL_BlockShape_formers q) = SOME cvTb ==>
       CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q j isRec)) ==>
    ?pkf. !m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pkf m).idxF j) ((pkf m).dsF j) ((pkf m).esF j) ((pkf m).srcsF j)
          ((pkf m).fvsPF j) ((pkf m).xFvsF j) ((pkf m).xrestF j)
Proof
  rpt strip_tac >>
  qsuff_tac `!m. ?pk. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          (pk.idxF j) (pk.dsF j) (pk.esF j) (pk.srcsF j)
          (pk.fvsPF j) (pk.xFvsF j) (pk.xrestF j)`
  >- (simp[SKOLEM_THM] >> strip_tac >> qexists_tac `f` >> simp[]) >>
  gen_tac >> Cases_on `m < CL_BlockShape_k q` >> simp[] >>
  `?cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >>
  qspec_then `L` mp_tac CL_Model_blockCtorFunsAt >> simp[] >>
  disch_then (qspecl_then [`FF`,`envI`,`mpX`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`q`,`CL_BlockShape_formers q`,`isRec`,`m`,`cvTa`,`CL_List_getD (CL_BlockShape_memberCtors q) m []`] mp_tac) >>
  simp[] >> disch_then irule >> rpt strip_tac >> TRY (res_tac >> NO_TAC) >>
  qspecl_then [`envI`,`q`,`FF`,`sortsss`,`cvTa`,`m`] mp_tac blockDatum_ctor_facts >> simp[] >>
  strip_tac >> first_x_assum drule >> strip_tac >> metis_tac[]
QED
Theorem bdo_fields:
  (CL_Model_blockDataOf L q pk uOf ppsOf).nP = q.nP /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).k = CL_BlockShape_k q /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).nInst = 0 /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).resSort = q.resSort /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).isProp = q.isProp /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).large = q.large /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).memberNames = CL_BlockShape_memberNames q /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).nIdxs = CL_BlockShape_nIdxs q /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).telescope = (\m. OPTION_MAP (\x. x.cvT) (oEL m q.members)) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).ppsM = ppsOf /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).uM = uOf /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM = (\c. CL_List_getD (CL_BlockShape_memberCtors q) c []) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).idxF = (\c j. (pk c).idxF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).dsF = (\c j. (pk c).dsF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).esF = (\c j. (pk c).esF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).srcsF = (\c j. (pk c).srcsF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).fvsPF = (\c j. (pk c).fvsPF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).xFvsF = (\c j. (pk c).xFvsF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).xrestF = (\c j. (pk c).xrestF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).absFF = (\c j. (pk c).absF j) /\
  (CL_Model_blockDataOf L q pk uOf ppsOf).nfFF = (\c j. (pk c).nf j)
Proof
  simp [CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def]
QED

Theorem bdo_namesOk:
  !(L:'V CL_SetTheory_ops) q pk uOf ppsOf.
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    CL_Model_BlockNamesOk (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_formers q)
Proof
  rw[CL_Model_BlockNamesOk_def, bdo_fields, CL_Model_BlockData_memberName_def] >>
  CCONTR_TAC >> qpat_x_assum `oEL _ _ = _` mp_tac >>
  simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def, CL_BlockShape_memberCtors_def] >>
  fs[CL_BlockShape_k_def]
QED

Theorem bshape_facts:
  !q. MAP (\x. x.cvT) q.members = CL_BlockShape_formers q /\
      LENGTH (CL_BlockShape_memberNames q) = CL_BlockShape_k q /\
      LENGTH (CL_BlockShape_memberCtors q) = CL_BlockShape_k q /\
      LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q /\
      LENGTH (CL_BlockShape_nIdxs q) = CL_BlockShape_k q /\
      (!c. c < CL_BlockShape_k q ==> oEL c (CL_BlockShape_memberCtors q) = SOME (CL_List_getD (CL_BlockShape_memberCtors q) c []))
Proof
  simp[CL_BlockShape_formers_def, CL_BlockShape_memberNames_def, CL_BlockShape_memberCtors_def, CL_BlockShape_k_def, CL_BlockShape_nIdxs_def] >>
  rpt strip_tac >> simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

Theorem bshape_ctorLt:
  !q c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> c < CL_BlockShape_k q
Proof
  rpt strip_tac >> CCONTR_TAC >> qpat_x_assum `oEL _ _ = _` mp_tac >>
  fs[CL_List_getD_def, oEL_THM, CL_Option_getD_def, CL_BlockShape_memberCtors_def, CL_BlockShape_k_def]
QED

Theorem bdo_absRead:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor psi. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).absF j psi = CL_Model_nfFieldsRead (FST mpX) envI (q.nP + CL_BlockShape_k q) (SND ctor) ((pk c).nf j) psi) ==>
    !c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor
Proof
  rpt strip_tac >>
  qspec_then `L` mp_tac CL_Model_BlockCtorDataI_storedCtorFacts >> simp[] >>
  disch_then (qspecl_then [`envI`,`FST mpX`] assume_tac) >> rfs[] >>
  qspec_then `L` mp_tac CL_Model_blockAbsRead_of_run >> simp[] >>
  disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>
  simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts] >>
  disch_then (qspec_then `posKs` mp_tac) >> simp[] >>
  rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[CL_Model_BlockData_params_def, CL_Model_BlockData_memberName_def, bdo_fields])) >>
  disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (drule bshape_ctorLt >> simp[] >> NO_TAC) >>
  `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  TRY (simp[CL_Model_BlockData_absF_def, bdo_fields] >> rpt strip_tac >> res_tac >> fs[] >> NO_TAC) >>
  rpt strip_tac >> fs[CL_Model_BlockData_memberName_def, bdo_fields] >> first_x_assum irule >> res_tac >> simp[] >> metis_tac[]
QED

Theorem bcdi_proj:
  !L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP xFvs xrest.
    CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP xFvs xrest ==>
    CL_Model_CtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs /\
    (!psi. LENGTH (ds psi) = nP + nF) /\ (!psi. LENGTH (Es psi) = nIdx) /\
    (!psi. CL_Semantics_DomsBelow 0 (ds psi)) /\
    (!psi1 psi2. (!q. MEM q cvC.levelParams ==> psi1 q = psi2 q) ==> ds psi1 = ds psi2 /\ Es psi1 = Es psi2)
Proof
  rpt gen_tac >> rewrite_tac[CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >> rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (res_tac >> NO_TAC) >> metis_tac[]
QED

Theorem bdo_holeCtx:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    CL_Model_BlockHoleCtxFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec
Proof
  rpt strip_tac >>
  simp[CL_Model_BlockHoleCtxFacts_def, bdo_fields, CL_Model_BlockData_nIdxAt_def, CL_Model_BlockCtorRead_def, CL_Model_BlockData_memberName_def, CL_Model_BlockData_params_def] >>
  rpt strip_tac >> res_tac >> fs[] >> drule bshape_ctorLt >> strip_tac >> res_tac
QED

Theorem bdo_declShapes:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    !psi c. c < CL_Model_BlockData_N (CL_Model_blockDataOf L q pk uOf ppsOf) ==>
      !j. j < LENGTH ((CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM c) ==>
        CL_Model_DeclaredFieldShapes L (CL_Model_blockDataOf L q pk uOf ppsOf).k (CL_Model_blockDataOf L q pk uOf ppsOf).nP
          (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi) (CL_Model_BlockData_nIdxAt (CL_Model_blockDataOf L q pk uOf ppsOf))
          (\t. FST mpX (CL_Model_BlockData_memberName (CL_Model_blockDataOf L q pk uOf ppsOf) t) psi)
          (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk uOf ppsOf) psi))
          (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j)
          (CL_List_getD (CL_Model_BlockData_Fss (CL_Model_blockDataOf L q pk uOf ppsOf) c psi) j [])
Proof
  rpt gen_tac >> rpt disch_tac >>
  `CL_Model_BlockHoleCtxFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec` by (irule bdo_holeCtx >> simp[] >> metis_tac[]) >>
  qspec_then `L` mp_tac CL_Model_blockDeclaredShapes_of_run >> simp[] >>
  disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>
  simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def] >>
  disch_then (qspec_then `posKs` mp_tac) >> simp[] >>
  rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[CL_Model_BlockData_params_def, CL_Model_BlockData_memberName_def, bdo_fields])) >> simp[]
QED

Theorem bdo_holeFacts:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    0 < CL_BlockShape_k q ==>
    (!m1 m2. m1 < CL_BlockShape_k q ==> m2 < CL_BlockShape_k q ==> !psi rho.
       CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m1 psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m2 psi))) rho) ==>
    CL_Model_BlockHoleFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q)
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!t psi. t < CL_BlockShape_k q ==> LENGTH (ppsOf t psi) = q.nP + CL_List_getD (CL_BlockShape_nIdxs q) t 0` by (
     rpt strip_tac >> `?cvTb. oEL t (CL_BlockShape_formers q) = SOME cvTb` by simp[oEL_THM] >>
     res_tac >> fs[CL_Model_FormerData_def]) >>
  simp[CL_Model_BlockHoleFacts_def] >> rpt conj_tac
  >- (simp[CL_Model_BlockCtorRead_def, bdo_fields, CL_Model_BlockData_N_def, CL_Model_BlockData_nIdxAt_def, CL_Model_BlockData_memberName_def] >> rpt strip_tac >> res_tac)
  >- (`CL_Model_BlockHoleCtxFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec` by (irule bdo_holeCtx >> simp[] >> metis_tac[]) >>   qspec_then `L` mp_tac CL_Model_blockDeclaredShapes_of_run >> simp[] >>   disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>   disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>   simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def] >>   disch_then (qspec_then `posKs` mp_tac) >> simp[] >>   rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[CL_Model_BlockData_params_def, CL_Model_BlockData_memberName_def, bdo_fields])) >> simp[])
  >- (simp[CL_Model_BlockData_params_def, bdo_fields] >> res_tac >> simp[])
  >- (simp[CL_Model_BlockData_toLfp_def, bdo_fields] >> rpt strip_tac >> res_tac >> simp[])
  >- (simp[CL_Model_BlockData_toLfp_def, CL_Model_BlockData_params_def, bdo_fields] >> rpt strip_tac >> qpat_x_assum `!m1 m2. _` (qspecl_then [`0`,`m1`] mp_tac) >> simp[] >> metis_tac[])
  >- (simp[CL_Model_BlockData_toLfp_def, CL_Model_BlockData_params_def, bdo_fields] >> rpt strip_tac >> qpat_x_assum `!m1 m2. _` (qspecl_then [`m1`,`0`] mp_tac) >> simp[] >> metis_tac[]) >>
  simp[CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def, CL_Model_BlockData_IdsM_def] >>
  rpt strip_tac >>
  `?ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor` by (simp[oEL_THM] >> fs[]) >>
  drule CL_Model_essOfR_fixCtorDataList_getD >> simp[] >> disch_then kall_tac >>
  res_tac >> drule bcdi_proj >> simp[]
QED

Theorem bdo_nfFacts:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    CL_WhnfNamesFree envI (CL_BlockShape_memberNames q) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> ~CL_Expr_occDeep (CL_BlockShape_memberNames q) cvTb.type) ==>
    !c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_lpDefF (CL_BlockShape_lps q) ((pk c).nf j) /\
      ~CL_Expr_nestOcc (CL_BlockShape_memberNames q) 0 0 ((pk c).nf j)
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> strip_tac >>
  `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  qspec_then `L` mp_tac CL_Model_BlockCtorDataI_storedCtorFacts >> simp[] >>
  disch_then (qspecl_then [`envI`,`FST mpX`] assume_tac) >> rfs[] >>
  res_tac >> simp[] >> conj_tac
  >- (qspec_then `L` mp_tac CL_Model_blockRunLink >> simp[] >>
      disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>
      disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>
      simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def, CL_Model_BlockData_params_def] >>
      disch_then (qspec_then `posKs` mp_tac) >> simp[] >>
      rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[])) >>
      disch_then (qspec_then `\v. 0` mp_tac) >> simp[] >>
      disch_then (drule_then drule) >> impl_tac >- (first_x_assum irule >> res_tac >> simp[] >> metis_tac[]) >> simp[])
  >- (qspec_then `L` mp_tac CL_Model_blockRunNf_nestOcc >> simp[] >>
      disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>
      disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>
      simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def] >>
      disch_then (qspec_then `posKs` mp_tac) >> simp[] >>
      rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[])) >> simp[])
QED

Theorem bdo_grade:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    !psi c. c < CL_Model_BlockData_N (CL_Model_blockDataOf L q pk uOf ppsOf) ==>
      !j. j < LENGTH ((CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM c) ==>
        (CL_Semantics_DomsBelow ((CL_Model_blockDataOf L q pk uOf ppsOf).nP + (CL_Model_blockDataOf L q pk uOf ppsOf).k) (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j) /\
         (!e. MEM e (CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j) ==>
            CL_Term_Term_bvarsBelow ((CL_Model_blockDataOf L q pk uOf ppsOf).nP + (CL_Model_blockDataOf L q pk uOf ppsOf).k + LENGTH (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j)) e)) /\
        (!rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk uOf ppsOf) psi)) rhop ==>
           !X. CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)).w psi)
                 (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)).N
                 (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop) X ==>
               CL_Semantics_FieldsOkB L (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi)
                 (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop X)
                 (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j) /\
               !fs. CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop X)
                      (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j) fs ==>
                    !e. MEM e (CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j) ==>
                      CL_Semantics_WellDenoted L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop X)) e)
Proof
  rpt gen_tac >> rpt disch_tac >>
  `CL_Model_BlockHoleCtxFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec` by (irule bdo_holeCtx >> simp[] >> metis_tac[]) >>
  qspec_then `L` mp_tac CL_Model_blockHoleGrade_of_run >> simp[] >>
  disch_then (qspecl_then [`envI`,`mpX`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`FF`,`CL_Model_blockDataOf L q pk uOf ppsOf`,`CL_BlockShape_lps q`,`q`,`isRec`,`q`] mp_tac) >>
  simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def] >>
  disch_then (qspec_then `posKs` mp_tac) >> simp[] >>
  rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[])) >> simp[]
QED

Theorem bdo_chains:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    0 < CL_BlockShape_k q ==>
    (!m1 m2. m1 < CL_BlockShape_k q ==> m2 < CL_BlockShape_k q ==> !psi rho.
       CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m1 psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m2 psi))) rho) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
       !psi rhop. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf j psi))) rhop ==>
         CL_Semantics_IdxOk L (uOf j psi) rhop (DROP q.nP (ppsOf j psi))) ==>
    !psi.
      (!rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk uOf ppsOf) psi)) rhop ==>
         CL_Semantics_BlockChainsOkG L (CL_Model_BlockData_N (CL_Model_blockDataOf L q pk uOf ppsOf))
           (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi) rhop
           (\c. (CL_Model_blockDataOf L q pk uOf ppsOf).uM c psi)
           (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk uOf ppsOf) c psi)
           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi)) /\
      (!c. c < CL_Model_BlockData_N (CL_Model_blockDataOf L q pk uOf ppsOf) ==>
         !chain. MEM chain (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi c) ==>
           CL_Semantics_DomsBelow ((CL_Model_blockDataOf L q pk uOf ppsOf).nP + 2) chain)
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >>
  `CL_Model_BlockHoleFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q)` by (irule bdo_holeFacts >> simp[] >> metis_tac[]) >>
  qspecl_then [`L`,`envI`,`mpX`,`q`,`pk`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_grade >> IMPS >> strip_tac >>
  qspec_then `L` mp_tac CL_Model_blockHoleChains_facts >> simp[] >>
  disch_then (qspecl_then [`envI`,`FST mpX`] mp_tac) >> simp[] >>
  disch_then (drule_then (qspec_then `psi` mp_tac)) >>
  impl_tac >- (
    simp[CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_params_def, CL_Model_BlockData_IdsM_def] >>
    rpt strip_tac >>
    FIRST [
      `?cvTa. oEL c (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >>
        first_x_assum (drule_then irule) >> qpat_x_assum `!m1 m2. _` (qspecl_then [`0`,`c`] mp_tac) >> simp[] >> metis_tac[] >> NO_TAC,
      `?cvTa. oEL c (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >>
        res_tac >> fs[CL_Model_FormerData_def] >>
        qspecl_then [`0`,`ppsOf c psi`,`q.nP`] mp_tac CL_Model_DomsBelow_drop >> simp[] >> NO_TAC,
      qpat_x_assum `!psi c. _` (qspecl_then [`psi`,`c`] mp_tac) >> simp[CL_Model_BlockData_N_def, bdo_fields] >>
        disch_then drule >> strip_tac >> res_tac >> fs[] >> NO_TAC,
      qpat_x_assum `!psi c. _` (qspecl_then [`psi`,`c`] mp_tac) >> simp[CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_params_def] >> disch_then (qspec_then `j` mp_tac) >> simp[] >> strip_tac >> first_x_assum (qspec_then `rhop` mp_tac) >> simp[] >> disch_then drule >> strip_tac >> res_tac]) >>
  simp[]
QED

Theorem lfp_holeTm_eta:
  !(D:'V CL_Model_LfpDatum) psi. CL_Model_LfpDatum_holeTm D psi = (\m. CL_Semantics_holeTmAV (D.u m psi) m (D.ids m psi))
Proof
  simp[FUN_EQ_THM, CL_Model_LfpDatum_holeTm_def]
QED
Theorem wp_absFE:
  !(L:'V CL_SetTheory_ops) d. CL_Model_BlockData_absF (CL_Model_BlockData_withPhi L d) = CL_Model_BlockData_absF d /\
    CL_Model_BlockData_absE (CL_Model_BlockData_withPhi L d) = CL_Model_BlockData_absE d
Proof
  simp[FUN_EQ_THM, CL_Model_BlockData_absF_def, CL_Model_BlockData_withPhi_def, CL_Model_BlockData_absE_def,
       CL_Model_BlockData_Fss_def, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def]
QED
Theorem bdo_Phi:
  !(L:'V CL_SetTheory_ops) q pk uOf ppsOf psi rhop.
    (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)).Phi psi rhop =
      CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop /\
    (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)).inj psi =
      (\c j fs. if (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)).w psi = 0 then CL_SetTheory_pt L
                else CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))
Proof
  rpt gen_tac >>
  simp[CL_Model_blockDataOf_def, wp_absFE] >>
  simp[CL_Model_BlockData_toLfp_def, CL_Model_BlockData_withPhi_def, CL_Model_LfpDatum_holeOp_def, CL_Model_LfpDatum_holeChains_def, CL_Model_BlockData_N_def, CL_Model_BlockData_w_def,
       CL_Model_BlockData_IdsM_def, CL_Model_BlockData_params_def, FUN_EQ_THM, lfp_holeTm_eta, wp_absFE]
QED

Theorem bdo_acc:
  !(L:'V CL_SetTheory_ops) envI mpX q pk uOf ppsOf FF posKs isRec.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
    (!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpX) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpX) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)) ==>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho) ==>
    (!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpX)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
    (!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==>
      CL_Model_BlockAbsRead L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) c j ctor) ==>
    0 < CL_BlockShape_k q ==>
    (!m1 m2. m1 < CL_BlockShape_k q ==> m2 < CL_BlockShape_k q ==> !psi rho.
       CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m1 psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m2 psi))) rho) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
       !psi rhop. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf j psi))) rhop ==>
         CL_Semantics_IdxOk L (uOf j psi) rhop (DROP q.nP (ppsOf j psi))) ==>
    (?mk. (CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk)) /\ FST mk = FST mpX /\
          CL_Model_LfpCover L envI (SND mk) (CL_BlockShape_memberNames q)) ==>
    !psi rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk uOf ppsOf) psi)) rhop ==>
      CL_SetTheory_AccW L (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi) (CL_Model_blockDataOf L q pk uOf ppsOf).k
        (CL_Semantics_blockIdx L (\c. (CL_Model_blockDataOf L q pk uOf ppsOf).uM c psi) rhop (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk uOf ppsOf) c psi))
        (CL_Semantics_blockPhiG L (CL_Model_blockDataOf L q pk uOf ppsOf).k (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi) rhop
           (\c. (CL_Model_blockDataOf L q pk uOf ppsOf).uM c psi) (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk uOf ppsOf) c psi)
           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi)) /\
      ?A1. (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi <> 0 ==> L.Mem A1 (CL_SetTheory_tg L (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi))) /\
        CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi rhop A1
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> disch_tac >>
  `CL_Model_BlockHoleCtxFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec` by (irule bdo_holeCtx >> simp[] >> metis_tac[]) >>
  `CL_Model_BlockHoleFacts L envI (FST mpX) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q)` by (irule bdo_holeFacts >> simp[] >> metis_tac[]) >>
  qspecl_then [`L`,`envI`,`mpX`,`q`,`pk`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_grade >> IMPS >> strip_tac >>
  qspec_then `L` mp_tac CL_Model_blockAcc_of_run >> simp[] >>
  disch_then (qspecl_then [`FF`,`envI`,`mpX`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`CL_Model_blockDataOf L q pk uOf ppsOf`,`q`,`isRec`,`q`,`posKs`] mp_tac) >>
  simp[bdo_namesOk, bdo_fields, CL_Model_BlockData_nIdxAt_def, bshape_facts, CL_Model_BlockData_memberName_def] >>
  rpt (impl_tac >- (rpt strip_tac >> res_tac >> fs[] >> NO_TAC)) >>
  disch_then (qspecl_then [`psi`,`rhop`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt strip_tac >> qpat_x_assum `!psi c. _` (qspecl_then [`psi`,`c`] mp_tac) >> simp[CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_params_def] >>
     disch_then (qspec_then `j` mp_tac) >> simp[] >> disch_then (mp_tac o CONJUNCT2) >> disch_then (qspec_then `rhop` mp_tac) >> fs[CL_Model_BlockData_params_def, bdo_fields] >>
     disch_then (qspec_then `X` mp_tac) >> impl_tac >- (irule CL_SetTheory_InTupleSpace_toU >> simp[]) >> simp[]) >>
  strip_tac >> reverse conj_tac >- (qexists_tac `A` >> fs[CL_Model_BlockData_toLfp_def]) >>
  simp[CL_SetTheory_AccW_def] >> qexists_tac `A` >> conj_tac >- fs[CL_Model_BlockData_toLfp_def] >>
  qabbrev_tac `D = CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)` >>
  `CL_Model_LfpDatum_HoleTmOk L D psi rhop` by (
     simp[CL_Model_LfpDatum_HoleTmOk_def, Abbr`D`, CL_Model_BlockData_toLfp_def, bdo_fields, CL_Model_BlockData_IdsM_def] >>
     rpt strip_tac >> `?cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >>
     first_x_assum drule >> disch_then (qspecl_then [`psi`,`rhop`] mp_tac) >>
     impl_tac >- (qpat_x_assum `!m1 m2. _` (qspecl_then [`0`,`m`] mp_tac) >> fs[CL_Model_BlockData_params_def, bdo_fields]) >>
     simp[CL_Semantics_IdxOk_def]) >>
  `D.Phi psi rhop = CL_Model_LfpDatum_holeOp L D psi rhop /\ D.inj psi = (\c j fs. if D.w psi = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))` by simp[Abbr`D`, bdo_Phi] >>
  `!c. c < D.N ==> !j. j < D.nctors c ==> LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi)` by (
     simp[Abbr`D`, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_absE_def] >>
     rpt strip_tac >> qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _` mp_tac >> simp[CL_Model_BlockHoleFacts_def, CL_Model_BlockData_N_def, bdo_fields]) >>
  `CL_SetTheory_AccTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop) A` by (
     qspec_then `L` mp_tac CL_Model_LfpDatum_FitAcc_accTuple >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (drule_then mp_tac) >> simp[] >> disch_then irule >>
     rpt strip_tac >> qspec_then `L` mp_tac CL_Model_LfpDatum_holeOp_fibre >> simp[] >> disch_then (qspecl_then [`D`,`psi`,`rhop`] mp_tac) >> simp[] >>
     impl_tac >- simp[Abbr`D`, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def] >> disch_then irule >> simp[]) >>
  `CL_Model_LfpDatum_idx L D psi rhop = CL_Semantics_blockIdx L (\c. uOf c psi) rhop (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk uOf ppsOf) c psi)` by simp[FUN_EQ_THM, CL_Model_LfpDatum_idx_def, CL_Semantics_blockIdx_def, Abbr`D`, CL_Model_BlockData_toLfp_def, bdo_fields] >>
  qpat_x_assum `CL_SetTheory_AccTuple _ _ _ _ _ _ _ _` mp_tac >> simp[CL_Model_LfpDatum_holeOp_def] >>
  simp[Abbr`D`, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def, bdo_fields]
QED

Theorem flat_distinct_mem:
  !(ls:'a list list) l. ALL_DISTINCT (FLAT ls) /\ MEM l ls ==> ALL_DISTINCT l
Proof
  Induct >> rw[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem flat_distinct_disj:
  !(ls:'a list list) i j x. ALL_DISTINCT (FLAT ls) /\ i < LENGTH ls /\ j < LENGTH ls /\ i <> j /\ MEM x (EL i ls) ==> ~MEM x (EL j ls)
Proof
  Induct >> rw[] >> Cases_on `i` >> Cases_on `j` >> fs[ALL_DISTINCT_APPEND, MEM_FLAT]
  >- (metis_tac[MEM_EL])
  >- (metis_tac[MEM_EL])
  >> metis_tac[]
QED

Theorem bshape_ctor_names:
  !q. MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors q) =
      FLAT (MAP (MAP (\(x:CL_ConstantVal # num). (FST x).name)) (CL_BlockShape_memberCtors q)) /\
      (!m. m < CL_BlockShape_k q ==> MEM (CL_List_getD (CL_BlockShape_memberCtors q) m []) (CL_BlockShape_memberCtors q)) /\
      (!m c. MEM c (CL_List_getD (CL_BlockShape_memberCtors q) m []) ==> MEM c (CL_BlockShape_allCtors q))
Proof
  rw[CL_BlockShape_allCtors_def, CL_BlockShape_memberCtors_def, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]
  >- (irule CL_Model_getD_mem >> fs[CL_BlockShape_k_def])
  >> fs[MEM_FLAT, MEM_MAP, CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  Cases_on `m < LENGTH q.members` >> fs[EL_MAP] >> metis_tac[MEM_EL]
QED

Theorem getD_of_oEL:
  !(l:'a list) i x d. oEL i l = SOME x ==> CL_List_getD l i d = x
Proof
  simp[CL_List_getD_def, CL_Option_getD_def]
QED

Theorem bdo_stage:
  !(L:'V CL_SetTheory_ops) q pk pk0 uOf ppsOf mpR envI FF isRec sortsss.

    CL_SetTheory L ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.levelParams = CL_BlockShape_lps q) ==>
    (!m1 m2. m1 < CL_BlockShape_k q ==> m2 < CL_BlockShape_k q ==> !psi rho.
       CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m1 psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m2 psi))) rho) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerData L envI (FST mpR) cvTa (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) j 0) q.resSort (ppsOf j)) ==>
    (!j psi. LENGTH (DROP q.nP (ppsOf j psi)) = CL_List_getD (CL_BlockShape_nIdxs q) j 0) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==>
       !psi rhop. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf j psi))) rhop ==>
         CL_Semantics_IdxOk L (uOf j psi) rhop (DROP q.nP (ppsOf j psi))) ==>
    (!psi.
      (!rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi)) rhop ==>
         CL_Semantics_BlockChainsOkG L (CL_Model_BlockData_N (CL_Model_blockDataOf L q pk0 uOf ppsOf))
           (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi) rhop
           (\c. (CL_Model_blockDataOf L q pk0 uOf ppsOf).uM c psi)
           (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk0 uOf ppsOf) c psi)
           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi)) /\
      (!c. c < CL_Model_BlockData_N (CL_Model_blockDataOf L q pk0 uOf ppsOf) ==>
         !chain. MEM chain (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi c) ==>
           CL_Semantics_DomsBelow ((CL_Model_blockDataOf L q pk0 uOf ppsOf).nP + 2) chain)) ==>
    (!psi rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi)) rhop ==>
      CL_SetTheory_AccW L (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi) (CL_Model_blockDataOf L q pk0 uOf ppsOf).k
        (CL_Semantics_blockIdx L (\c. (CL_Model_blockDataOf L q pk0 uOf ppsOf).uM c psi) rhop (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk0 uOf ppsOf) c psi))
        (CL_Semantics_blockPhiG L (CL_Model_blockDataOf L q pk0 uOf ppsOf).k (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi) rhop
           (\c. (CL_Model_blockDataOf L q pk0 uOf ppsOf).uM c psi) (\c. CL_Model_BlockData_IdsM (CL_Model_blockDataOf L q pk0 uOf ppsOf) c psi)
           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi)) /\
      ?A1. (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi <> 0 ==> L.Mem A1 (CL_SetTheory_tg L (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi))) /\
        CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi rhop A1) ==>
    (!psi. CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi = CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi) ==>
    (!m. (pk m).absF = (pk0 m).absF /\ (pk m).nf = (pk0 m).nf) ==>
    (!c j ctor (psi:CL_Name -> num). oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j = CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi c j) ==>
    (!psi c. c < CL_Model_BlockData_N (CL_Model_blockDataOf L q pk uOf ppsOf) ==>
      !j. j < LENGTH ((CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM c) ==>
        CL_Model_DeclaredFieldShapes L (CL_Model_blockDataOf L q pk uOf ppsOf).k (CL_Model_blockDataOf L q pk uOf ppsOf).nP
          (CL_Model_BlockData_w (CL_Model_blockDataOf L q pk uOf ppsOf) psi) (CL_Model_BlockData_nIdxAt (CL_Model_blockDataOf L q pk uOf ppsOf))
          (\t. FST mpR (CL_Model_BlockData_memberName (CL_Model_blockDataOf L q pk uOf ppsOf) t) psi)
          (REVERSE (CL_Model_BlockData_params (CL_Model_blockDataOf L q pk uOf ppsOf) psi))
          (CL_Model_BlockData_absF (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j)
          (CL_List_getD (CL_Model_BlockData_Fss (CL_Model_blockDataOf L q pk uOf ppsOf) c psi) j [])) ==>
    (!t. t < CL_BlockShape_k q ==> !psi. FST mpR (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) psi = CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf) t psi) ==>
    CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
    ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors q)) ==>
    (!(c:CL_ConstantVal # num). MEM c (CL_BlockShape_allCtors q) ==> (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
    (!m j ctor. m < CL_BlockShape_k q ==> oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
 ?sorts. oEL j (CL_List_getD sortsss m []) = SOME sorts /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    CL_Semantics_FieldsOkB L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi)) /\
    (~q.isProp ==> CL_Semantics_FieldsBound L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi))) /\
    (!bs. CL_Semantics_SpineFit L rho (DROP q.nP ((pk m).dsF j psi)) bs ==>
       (!E. MEM E ((pk m).esF j psi) ==> CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho) E) /\
       CL_Semantics_SpineFit L rho (DROP q.nP (ppsOf m psi)) (CL_Semantics_idxValsAt L rho ((pk m).esF j psi) bs))) /\
 LENGTH sorts = SND ctor /\
 (!i. i < SND ctor ==> ~q.isProp ==> CL_Level_leq (CL_List_getD sorts i CL_Level_zero) q.resSort = SOME T) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    !i. i < SND ctor ==> !ass. CL_Semantics_SpineFit L rho (TAKE i (DROP q.nP ((pk m).dsF j psi))) ass ==>
      L.Mem (CL_Semantics_interp L (CL_Semantics_consList ass rho) (CL_List_getD (DROP q.nP ((pk m).dsF j psi)) i CL_Term_instInhabitedTerm))
        (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts i CL_Level_zero))))) ==>
    CL_Model_BlockCtorsStage L FF (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)) envI
Proof
  rpt gen_tac >> rpt disch_tac >> simp[CL_Model_BlockCtorsStage_def] >> rpt conj_tac >|
  [(simp[CL_Model_blockLeafH_def]),
   (rpt strip_tac >> qpat_assum `!psi. CL_Model_LfpDatum_holeChains _ psi = _` (fn th => REWRITE_TAC[th]) >> qpat_assum `!psi. (!rhop. _) /\ _` (qspec_then `psi` (mp_tac o CONJUNCT1)) >> disch_then (qspec_then `rhop` mp_tac) >> SIMP_TAC (srw_ss()) [CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_params_def, CL_Model_BlockData_w_def, CL_Model_BlockData_IdsM_def] >> (impl_tac >- (qpat_x_assum `CL_Semantics_Sat _ _ _` mp_tac >> simp[CL_Model_BlockData_params_def, bdo_fields])) >> simp[]),
   (rpt gen_tac >> disch_tac >> qpat_assum `!psi rhop. _ ==> CL_SetTheory_AccW _ _ _ _ _ /\ _` (qspecl_then [`psi`,`rhop`] mp_tac) >> (impl_tac >- (qpat_x_assum `CL_Semantics_Sat _ _ _` mp_tac >> simp[CL_Model_BlockData_params_def, bdo_fields])) >> strip_tac >> qpat_assum `!psi. CL_Model_LfpDatum_holeChains _ psi = _` (fn th => REWRITE_TAC[th]) >> conj_tac >- (qpat_x_assum `CL_SetTheory_AccW _ _ _ _ _` mp_tac >> simp[bdo_fields, CL_Model_BlockData_w_def, CL_Model_BlockData_IdsM_def]) >> qexists_tac `A1` >> conj_tac >- fs[CL_Model_BlockData_w_def, bdo_fields] >>
  qspec_then `L` mp_tac CL_Model_LfpDatum_FitAcc_congr >> simp[] >> disch_then irule >> qexists_tac `CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  SIMP_TAC (srw_ss()) [CL_Model_BlockData_toLfp_def, bdo_fields, CL_Model_BlockData_N_def, CL_Model_BlockData_IdsM_def, CL_Model_BlockData_absF_def, CL_Model_BlockData_w_def] >>
  rpt strip_tac >> `?ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor` by simp[oEL_THM] >> qpat_assum `!c j ctor psi. _ ==> CL_Model_BlockData_absE _ _ _ _ = _` drule >> simp[]),
   (simp[bdo_fields]),
   (rpt strip_tac >> qspec_then `L` mp_tac CL_Model_DeclaredFieldShapes_congr_leaf >> simp[] >> disch_then irule >>
  qexists_tac `\t. FST mpR (CL_Model_BlockData_memberName (CL_Model_blockDataOf L q pk uOf ppsOf) t) psi` >>
  conj_tac >- simp[CL_Model_BlockData_memberName_def, bdo_fields] >>
  qpat_assum `!psi c. _ ==> !j. _ ==> CL_Model_DeclaredFieldShapes _ _ _ _ _ _ _ _ _` irule >> fs[CL_Model_BlockData_N_def, bdo_fields]),
   (rpt strip_tac >> qexistsl_tac [`(CL_List_getD q.members m CL_instInhabitedMemberShape).ctors`, `CL_List_getD sortsss m []`] >> fs[bdo_fields, CL_Model_BlockData_nIdxAt_def] >> irule CL_Model_blockCtorRuns_of >> simp[]),
   (rpt strip_tac >> simp[bdo_fields] >> irule flat_distinct_mem >> qexists_tac `MAP (MAP (\(x:CL_ConstantVal # num). (FST x).name)) (CL_BlockShape_memberCtors q)` >> fs[GSYM bshape_ctor_names, bdo_fields, MEM_MAP] >> metis_tac[bshape_ctor_names]),
   (rpt strip_tac >> res_tac),
   (rpt strip_tac >> fs[bdo_fields] >> `MEM ctor (CL_BlockShape_allCtors q)` by (qspec_then `q` strip_assume_tac bshape_ctor_names >> qpat_x_assum `!m c. MEM c _ ==> MEM c _` irule >> qexists_tac `m` >> simp[]) >> res_tac),
   (rpt strip_tac >> fs[bdo_fields] >> `MEM ctor (CL_BlockShape_allCtors q)` by (qspec_then `q` strip_assume_tac bshape_ctor_names >> qpat_x_assum `!m c. MEM c _ ==> MEM c _` irule >> qexists_tac `m` >> simp[]) >> res_tac),
   (rpt strip_tac >> fs[bdo_fields] >> `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  `!i. i < CL_BlockShape_k q ==> EL i (MAP (MAP (\(x:CL_ConstantVal # num). (FST x).name)) (CL_BlockShape_memberCtors q)) = MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_List_getD (CL_BlockShape_memberCtors q) i [])` by (rpt strip_tac >> `i < LENGTH (CL_BlockShape_memberCtors q)` by simp[bshape_facts] >> simp[EL_MAP, CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
  `MEM (FST cB).name (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_List_getD (CL_BlockShape_memberCtors q) c []))` by (qpat_assum `oEL j _ = SOME cB` (strip_assume_tac o REWRITE_RULE[oEL_EQ_EL]) >> simp[MEM_MAP, MEM_EL] >> qexists_tac `cB` >> simp[] >> qexists_tac `j` >> simp[]) >>
  qspecl_then [`MAP (MAP (\(x:CL_ConstantVal # num). (FST x).name)) (CL_BlockShape_memberCtors q)`,`c`,`m`,`(FST cB).name`] mp_tac flat_distinct_disj >>
  qspec_then `q` (fn th => REWRITE_TAC[GSYM (CONJUNCT1 th)]) bshape_ctor_names >> simp[bshape_facts]),
   (rpt strip_tac >> qpat_assum `!m1 m2. _` (qspecl_then [`m`,`c`] mp_tac) >> fs[bdo_fields] >> metis_tac[]),
   (rpt strip_tac >> fs[bdo_fields, CL_Model_BlockData_IdsM_def] >> `?cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb` by simp[oEL_THM] >> res_tac >> fs[CL_Model_FormerData_def]),
   (simp[CL_Model_BlockData_IdsM_def, CL_Model_BlockData_nIdxAt_def, bdo_fields]),
   (rpt strip_tac >> simp[CL_Semantics_BlockIdxOk_def, bdo_fields, CL_Model_BlockData_IdsM_def] >> rpt strip_tac >> qmatch_goalsub_rename_tac `uOf cc psi` >>
  `?cvTa. oEL cc (CL_BlockShape_formers q) = SOME cvTa` by (fs[bdo_fields] >> simp[oEL_THM]) >>
  qpat_assum `!j cvTa. oEL j _ = SOME cvTa ==> !psi rhop. _ ==> CL_Semantics_IdxOk _ _ _ _` drule >> disch_then irule >>
  qpat_assum `!m1 m2. _` (qspecl_then [`m`,`cc`] mp_tac) >> fs[bdo_fields] >> metis_tac[]),
   (simp[bdo_fields, CL_Model_BlockData_w_def, CL_Model_BlockData_IdsM_def] >> rpt (gen_tac ORELSE disch_tac) >> qpat_assum `!m j ctor. m < _ ==> _ ==> ?sorts. _` drule_all >> strip_tac >> simp[]),
   (simp[bdo_fields] >> rpt strip_tac >> fs[CL_BlockShape_formers_def, oEL_THM, EL_MAP])]
QED

Theorem bd_fss_single:
  !(d:'V CL_Model_BlockData) m ctor psi. d.ctorsM m = [ctor] ==>
    CL_Model_BlockData_Fss d m psi = [DROP d.nP (d.dsF m 0 psi)] /\
    (LENGTH (d.esF m 0 psi) = 0 ==> CL_Model_BlockData_Ess d m psi = [[]])
Proof
  rpt gen_tac >> strip_tac >> simp[CL_Model_BlockData_Fss_def, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >>
  simp[CL_Model_fixCtorDataList_def, CL_Model_fssOfR_def, CL_Model_essOfR_def]
QED

Theorem bdo_tables:
  !(L:'V CL_SetTheory_ops) q pk uOf ppsOf mpR envI FF isRec sortsss sOf.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpR) ==>
    CL_Model_BlockCtorsStage L FF (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)) envI ==>
    CL_Model_BlockHoleFacts L envI (FST mpR) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) ==>
    (!t. t < CL_BlockShape_k q ==> !psi. FST mpR (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) psi = CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf) t psi) ==>
    (q.isProp <=> CL_Level_isEquiv q.resSort CL_Level_zero = SOME T) ==>
    (!m j ctor. m < CL_BlockShape_k q ==> oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==> IS_SOME (CL_Expr_stripPis (q.nP + SND ctor) (FST ctor).type)) ==>
    (!(c:CL_ConstantVal # num). MEM c (CL_BlockShape_allCtors q) ==> (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> ?bs. CL_Expr_stripPis (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) m 0) cvTa.type = SOME (bs, CL_Expr_sort (sOf m))) ==>
    (!m psi. CL_Level_eval psi (sOf m) = CL_Level_eval psi q.resSort) ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> ~MEM cvTa.name CL_reservedBasisNames) ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpR)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    (!m j ctor. m < CL_BlockShape_k q ==> oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
 ?sorts. oEL j (CL_List_getD sortsss m []) = SOME sorts /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    CL_Semantics_FieldsOkB L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi)) /\
    (~q.isProp ==> CL_Semantics_FieldsBound L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi))) /\
    (!bs. CL_Semantics_SpineFit L rho (DROP q.nP ((pk m).dsF j psi)) bs ==>
       (!E. MEM E ((pk m).esF j psi) ==> CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho) E) /\
       CL_Semantics_SpineFit L rho (DROP q.nP (ppsOf m psi)) (CL_Semantics_idxValsAt L rho ((pk m).esF j psi) bs))) /\
 LENGTH sorts = SND ctor /\
 (!i. i < SND ctor ==> ~q.isProp ==> CL_Level_leq (CL_List_getD sorts i CL_Level_zero) q.resSort = SOME T) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    !i. i < SND ctor ==> !ass. CL_Semantics_SpineFit L rho (TAKE i (DROP q.nP ((pk m).dsF j psi))) ass ==>
      L.Mem (CL_Semantics_interp L (CL_Semantics_consList ass rho) (CL_List_getD (DROP q.nP ((pk m).dsF j psi)) i CL_Term_instInhabitedTerm))
        (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts i CL_Level_zero))))) ==>
    CL_Model_BlockTablesStage L FF (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)) envI
      (\m. CL_List_getD (CL_List_getD sortsss m []) 0 [])
Proof
  rpt gen_tac >> rpt disch_tac >> simp[CL_Model_BlockTablesStage_def, bdo_fields, CL_Model_BlockData_nIdxAt_def, CL_Model_BlockData_memberName_def, CL_Model_BlockData_w_def] >> rpt conj_tac >|
  [(rpt strip_tac >> qpat_x_assum `!m j ctor. _ ==> _ ==> IS_SOME _` (qspecl_then [`m`,`0`,`ctor`] mp_tac) >> simp[oEL_def]),
   (rpt strip_tac >> qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> ?bs. _` drule >> strip_tac >> drule CL_piResult_of_stripPis_sort >> strip_tac >> fs[CL_formerResSort_def] >> rpt BasicProvers.VAR_EQ_TAC >>
  irule CL_Level_isAlwaysZero_of_eval >> gen_tac >> drule CL_Level_isEquiv_sound >> disch_then (qspec_then `psi` mp_tac) >> simp[] >> strip_tac >> EVAL_TAC),
   (rpt strip_tac >> qspecl_then [`q`,`m`,`isRec`] mp_tac CL_Model_blockCapsAt_telescope >> `m < LENGTH q.members` by fs[CL_BlockShape_k_def] >> simp[CL_BlockShape_nIdxs_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP]),
   (gen_tac >> strip_tac >> `?cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >> `cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous` by (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> cvTa.name = _` drule >> simp[]) >> `~MEM cvTa.name CL_reservedBasisNames` by (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> ~MEM _ _` drule >> simp[]) >> metis_tac[]),
   (gen_tac >> strip_tac >> irule CL_Model_reservedBasisNames_str_rec >> `?cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >> `cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous` by (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> cvTa.name = _` drule >> simp[]) >> `~MEM cvTa.name CL_reservedBasisNames` by (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> ~MEM _ _` drule >> simp[]) >> metis_tac[]),
   (rpt strip_tac >> `MEM ctor (CL_BlockShape_allCtors q)` by (qspec_then `q` strip_assume_tac bshape_ctor_names >> qpat_x_assum `!m c. MEM c _ ==> MEM c _` irule >> qexists_tac `m` >> simp[]) >> res_tac),
   (rpt strip_tac >> `oEL 0 (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor` by simp[oEL_def] >> qpat_assum `!m j ctor. m < _ ==> _ ==> ?sorts. _` drule_all >> disch_then (qx_choose_then `sorts` strip_assume_tac) >> `CL_List_getD (CL_List_getD sortsss m []) 0 [] = sorts` by (irule getD_of_oEL >> simp[]) >> fs[]),
   (rpt strip_tac >> `oEL 0 (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor` by simp[oEL_def] >> qpat_assum `!m j ctor. m < _ ==> _ ==> ?sorts. _` drule_all >> disch_then (qx_choose_then `sorts` strip_assume_tac) >> `CL_List_getD (CL_List_getD sortsss m []) 0 [] = sorts` by (irule getD_of_oEL >> simp[]) >> res_tac >> fs[]),
   (rpt strip_tac >> qpat_assum `!m. m < _ ==> !j ctor. _ ==> CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> simp[]),
   (rpt strip_tac >> qpat_assum `!m. m < _ ==> !j ctor. _ ==> CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> simp[]),
   (rpt strip_tac >> qpat_assum `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_BlockCtorsStage_def]) >>
  `oEL 0 (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor` by simp[oEL_def] >>
  `LENGTH ((pk m).esF 0 psi) = 0` by (qpat_assum `!m. m < _ ==> !j ctor. _ ==> CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> simp[]) >>
  qspecl_then [`CL_Model_blockDataOf L q pk uOf ppsOf`,`m`,`ctor`,`psi`] mp_tac bd_fss_single >> simp[bdo_fields] >> strip_tac >>
  qspec_then `L` mp_tac CL_Model_blockHoleFold_params >> simp[] >> disch_then (qspecl_then [`envI`,`FST mpR`] mp_tac) >> simp[] >>
  disch_then (drule_then mp_tac) >> simp[bdo_fields] >> disch_then (qspecl_then [`CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)`,`psi`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`m`,`rho`,`ts`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY ((simp[bdo_fields]) >> NO_TAC) >> TRY ((qpat_assum `!m. m < _ ==> !psi. LENGTH (CL_Model_BlockData_IdsM _ _ _) = _` (qspec_then `m` mp_tac) >> (impl_tac >- simp[bdo_fields]) >> disch_then (qspec_then `psi` mp_tac) >> strip_tac >> qpat_x_assum `LENGTH _ = _` mp_tac >> SIMP_TAC (srw_ss()) [CL_Model_BlockData_nIdxAt_def, bdo_fields] >> qpat_assum `CL_List_getD (CL_BlockShape_nIdxs q) m 0 = 0` (fn th => REWRITE_TAC[th]) >> simp[LENGTH_NIL]) >> NO_TAC) >> TRY ((rpt strip_tac >> qpat_assum `!m. m < _ ==> !psi rhop. _ ==> CL_Semantics_BlockIdxOk _ _ _ _ _` (qspec_then `0` mp_tac) >> fs[bdo_fields, CL_Model_BlockData_params_def]) >> NO_TAC) >> TRY ((rpt strip_tac >> qspec_then `L` mp_tac CL_Model_blockOverride >> simp[] >> disch_then (qspecl_then [`envI`,`FST mpR`] mp_tac) >> simp[] >> disch_then drule >> disch_then (qspecl_then [`CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)`,`psi`] mp_tac) >> disch_then (qspecl_then [`rhop`,`m`,`j`,`i`,`ass`] mp_tac) >> (impl_tac >- (simp[CL_Model_BlockData_memberName_def, bdo_fields, CL_Model_BlockData_N_def] >> qpat_x_assum `j < _` mp_tac >> simp[])) >> simp[CL_Model_blockLeafH_def, bdo_fields]) >> NO_TAC))) >>
  simp[CL_Model_rChains_single_nil, CL_Model_blockLeafH_def, bdo_fields, CL_Model_BlockData_w_def] >>
  qpat_x_assum `_ ==> CL_Model_BlockData_Ess _ _ _ = _` mp_tac >> (impl_tac >- fs[LENGTH_NIL]) >> disch_then (fn th => REWRITE_TAC[th]) >> simp[CL_Model_rChains_single_nil]),
   (rpt strip_tac >> `oEL 0 (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor` by simp[oEL_def] >> qpat_assum `!m j ctor. m < _ ==> _ ==> ?sorts. _` drule_all >> disch_then (qx_choose_then `sorts` strip_assume_tac) >> `CL_List_getD (CL_List_getD sortsss m []) 0 [] = sorts` by (irule getD_of_oEL >> simp[]) >> fs[])]
QED

Theorem bdo_frames:
  !(L:'V CL_SetTheory_ops) FF envI q sortsss mpR pk ppsOf.
    CL_SetTheory L ==>
    CL_Model_EnvModel L envI (FST mpR) /\ CL_Model_EnvModelM L envI (FST mpR) (SND mpR) ==>
    CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
    (!(c:CL_ConstantVal # num). MEM c (CL_BlockShape_allCtors q) ==> (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
    LENGTH (CL_BlockShape_formers q) = CL_BlockShape_k q ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) ==>
    (!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> ~CL_Expr_hasFvar cvTa.type /\ CL_Expr_allLevelParamsDefined cvTa.levelParams cvTa.type /\ CL_Expr_looseBVarsBounded 0 cvTa.type) ==>
    (q.isProp <=> CL_Level_isEquiv q.resSort CL_Level_zero = SOME T) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerData L envI (FST mpR) cvTa (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) j 0) q.resSort (ppsOf j)) ==>
    (!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> !psi. ?B. FST mpR cvTa.name psi = CL_Semantics_mkLamsAV (ppsOf j psi) B) ==>
    (!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpR)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)) ==>
    !m j ctor. m < CL_BlockShape_k q ==> oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
 ?sorts. oEL j (CL_List_getD sortsss m []) = SOME sorts /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m psi))) rho <=> CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    CL_Semantics_FieldsOkB L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi)) /\
    (~q.isProp ==> CL_Semantics_FieldsBound L (CL_Level_eval psi q.resSort) rho (DROP q.nP ((pk m).dsF j psi))) /\
    (!bs. CL_Semantics_SpineFit L rho (DROP q.nP ((pk m).dsF j psi)) bs ==>
       (!E. MEM E ((pk m).esF j psi) ==> CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho) E) /\
       CL_Semantics_SpineFit L rho (DROP q.nP (ppsOf m psi)) (CL_Semantics_idxValsAt L rho ((pk m).esF j psi) bs))) /\
 LENGTH sorts = SND ctor /\
 (!i. i < SND ctor ==> ~q.isProp ==> CL_Level_leq (CL_List_getD sorts i CL_Level_zero) q.resSort = SOME T) /\
 (!psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP ((pk m).dsF j psi))) rho ==>
    !i. i < SND ctor ==> !ass. CL_Semantics_SpineFit L rho (TAKE i (DROP q.nP ((pk m).dsF j psi))) ass ==>
      L.Mem (CL_Semantics_interp L (CL_Semantics_consList ass rho) (CL_List_getD (DROP q.nP ((pk m).dsF j psi)) i CL_Term_instInhabitedTerm))
        (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts i CL_Level_zero))))
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  `?cvTb. oEL m (CL_BlockShape_formers q) = SOME cvTb` by simp[oEL_THM] >>
  qspecl_then [`envI`,`q`,`FF`,`sortsss`,`cvTb`,`m`] mp_tac blockDatum_ctor_facts >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >> qexists_tac `sorts` >> simp[] >>
  `cvTb.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous` by res_tac >>
  qpat_x_assum `CL_SumCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >> qpat_assum `cvTb.name = _` (fn th => REWRITE_TAC[th]) >> strip_tac >>
  qspec_then `L` mp_tac CL_Model_ctorFramesGen >> simp[] >> disch_then (qspecl_then [`envI`,`mpR`] mp_tac) >> simp[] >> disch_then drule >>
  disch_then (qspecl_then [`ppsOf m`,`(pk m).idxF j`,`(pk m).dsF j`,`(pk m).esF j`,`(pk m).srcsF j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY (res_tac >> fs[] >> NO_TAC) >>
     TRY (qpat_assum `!m. m < CL_BlockShape_k q ==> !j ctor. _ ==> CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> simp[] >> NO_TAC) >>
     qpat_assum `cvTb.name = _` (fn th => REWRITE_TAC[GSYM th]) >> res_tac >> simp[]) >>
  strip_tac >> simp[] >> rpt strip_tac >> qpat_assum `!psi rho. CL_Semantics_Sat _ (REVERSE (TAKE _ ((pk m).dsF j psi))) rho ==> CL_Semantics_FieldsOkB _ _ _ _ /\ _` drule >> strip_tac >> first_x_assum drule >> strip_tac >> res_tac
QED


(* Lean: ConLeche.Model.blockTablesStage_of  Model_Inductives_BlockDatum.lean:374 *)
Theorem CL_Model_blockTablesStage_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (envI:CL_Env) (p0:CL_BlockShape) (isRec:bool) (q:CL_BlockShape) (sortsss:CL_Level list list list) (isorts:CL_Level list list) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ms.cvT.levelParams = CL_BlockShape_lps p0) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_MemberAt FF env p0.nP ms) ==>
       ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
       ~MEM CL_boolTrueName (CL_BlockShape_memberNames q) /\
       ~MEM CL_boolFalseName (CL_BlockShape_memberNames q) ==>
       ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors q)) ==>
       (!(c:CL_ConstantVal # num).
          MEM c (CL_BlockShape_allCtors q) ==>
          (FST c).levelParams = CL_BlockShape_lps q /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ~MEM ms.cvT.name CL_reservedBasisNames) ==>
       CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 isRec =
         CL_Except_ok (envI, q) ==>
       CL_BlockCtorsRun CL_CheckMode_verified FF envI envI q q.members sortsss ==>
       CL_BlockIdxSortsRun CL_CheckMode_verified FF envI q q.members isorts ==>
       (!(posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
          CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) q (FST posKs)
            (FST (SND posKs))
            (SND (SND posKs)) ==>
          CL_Model_LfpCover L env (SND mp) [] ==>
          (?(pk:num -> CL_Model_BlockMemberPick) (uOf:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (mpI:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L envI (FST mpI) /\ CL_Model_EnvModelM L envI (FST mpI) (SND mpI)) /\
             CL_Model_BlockNamesOk (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_formers q) /\
             CL_Model_BlockTablesStage L FF (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q)
               (CL_BlockShape_formers q)
               q
               isRec
               (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf))
               envI
               (\(m:num). CL_List_getD (CL_List_getD sortsss m []) 0 []) /\
             CL_Model_BlockCtorsCore L envI (FST mpI) (CL_Model_blockDataOf L q pk uOf ppsOf)
               (CL_BlockShape_lps q)
               (CL_BlockShape_formers q)
               q
               isRec
               (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf))
               0 /\
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j ((CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM c) = SOME ctor ==>
                CL_Env_findQ envI (FST ctor).name = NONE) /\
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j ((CL_Model_blockDataOf L q pk uOf ppsOf).ctorsM c) = SOME ctor ==>
                (CL_Model_blockDataOf L q pk uOf ppsOf).nfFF c j =
                  CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) /\
             (!(n:CL_Name).
                (!(cvTb:CL_ConstantVal). MEM cvTb (CL_BlockShape_formers q) ==> n <> cvTb.name) ==>
                FST mpI n = FST mp n))))
Proof
rpt strip_tac >>
drule CL_checkBlockInds_shape >> strip_tac >>
sg `q.members = p0.members` >- (qpat_x_assum `q = _` (fn th => rw[th, CL_BlockShape_withSort_def])) >>
sg `0 < CL_BlockShape_k q` >- simp[CL_BlockShape_k_def] >>
qspecl_then [`L`,`env`,`mp`,`FF`,`p0`,`isRec`,`q`,`envI`] mp_tac blockDatum_dummy >> IMPS >> strip_tac >>
qpat_assum `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_BlockFormerFacts_def]) >>
mp_tac (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] (Q.SPECL [`envI`,`q`,`FF`,`sortsss`] blockDatum_ctor_facts)) >> IMPS >> strip_tac >>
sg `!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerInEnv L envI (FST mp') cvTa (CL_blockCapsAt q j isRec) /\ !psi. FST mp' cvTa.name psi = CL_Semantics_sumTyAV (CL_Level_eval psi q.resSort) (ppsOf j psi) []` >- (
  qspec_then `L` mp_tac CL_Model_formerInEnv_of >> IMPS >>
  disch_then (qspecl_then [`envI`,`FST mp'`] mp_tac) >> IMPS >>
  disch_then (qspecl_then [`MAP (\x. x.declared) p0.members`,`CL_BlockShape_formers q`,`\j. CL_blockCapsAt q j isRec`,`\j cvTa. !psi. FST mp' cvTa.name psi = CL_Semantics_sumTyAV (CL_Level_eval psi q.resSort) (ppsOf j psi) []`] mp_tac) >>
  BETA_TAC >> IMPS >> disch_then ACCEPT_TAC) >>
sg `q.isProp <=> CL_Level_isEquiv q.resSort CL_Level_zero = SOME T` >- (qpat_x_assum `q = _` (fn th => rw[th, CL_BlockShape_withSort_def])) >>
ABB `q = _` >> ABB `q.isProp <=> _` >> ABB `envI = _` >> ABB `p0.members = _` >> ABB `q.members = _` >>
sg `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> CL_Env_findQ env cvTb.name = NONE` >- (rw[blockDatum_mem_oEL] >> qpat_assum `!m cvTa. _ ==> CL_Env_findQ env _ = NONE` drule >> simp[]) >>
sg `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> MEM cvTb.name (CL_BlockShape_memberNames q)` >- (simp[CL_BlockShape_formers_def, CL_BlockShape_memberNames_def, MEM_MAP] >> metis_tac[]) >>
sg `!j cvTb. oEL j (CL_BlockShape_formers q) = SOME cvTb ==> ?cvS. oEL j (MAP (\x. x.declared) p0.members) = SOME cvS /\ cvS.name = cvTb.name` >- (rpt strip_tac >> `?cvS. oEL j (MAP (\x. x.declared) p0.members) = SOME cvS` by (fs[oEL_THM] >> metis_tac[]) >> qexists_tac `cvS` >> simp[] >> qpat_assum `!m cvS cvTa. _ ==> _ ==> CL_Model_FormerDeclared _ _ _ _ _` drule_all >> simp[CL_Model_FormerDeclared_def]) >>
sg `!t. t < CL_BlockShape_k q ==> ?cvTb. oEL t (CL_BlockShape_formers q) = SOME cvTb` >- (rpt strip_tac >> simp[oEL_THM]) >>
sg `!n. MEM n (CL_BlockShape_memberNames q) ==> CL_Env_findQ env n = NONE` >- (rpt strip_tac >> `?cv. MEM cv (CL_BlockShape_formers q) /\ cv.name = n` by (fs[CL_BlockShape_memberNames_def, CL_BlockShape_formers_def, MEM_MAP] >> metis_tac[]) >> metis_tac[]) >>
qpat_assum `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _` (fn th => assume_tac (MATCH_MP bff_ofDcl th) >> assume_tac (MATCH_MP bff_dclOf th)) >>
sg `?mk. (CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk)) /\ FST mk = FST mp' /\ CL_Model_LfpCover L envI (SND mk) (CL_BlockShape_memberNames q)` >- (
  qspec_then `L` mp_tac CL_Model_lfpCover_formers >> IMPS >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >> IMPS >>
  disch_then (qspecl_then [`envI`,`q`,`isRec`,`MAP (\x. x.declared) p0.members`] mp_tac) >>
  impl_tac >- fs[markerTheory.Abbrev_def] >>
  disch_then (qspec_then `mp'` mp_tac) >> IMPS >>
  impl_tac >- (rpt strip_tac >> qpat_assum `!cvS. MEM cvS _ ==> ?cvTb. _` drule >> strip_tac >> qpat_assum `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> CL_Env_findQ env cvTb.name = NONE` drule >> simp[]) >>
  impl_tac >- (rpt strip_tac >> qpat_assum `!n. _ ==> FST mp' n = FST mp n` irule >> rw[blockDatum_mem_oEL] >> qpat_assum `!j cvTb. oEL j _ = SOME cvTb ==> ?cvS. _` drule >> strip_tac >> `MEM cvS (MAP (\x. x.declared) p0.members)` by metis_tac[blockDatum_mem_oEL] >> qpat_x_assum `!cvTb. MEM cvTb (MAP _ _) ==> n <> _` drule >> simp[]) >>
  disch_then (qspec_then `CL_BlockShape_memberNames q` mp_tac) >> impl_tac >- (rpt strip_tac >> qpat_assum `!cvS. MEM cvS _ ==> ?cvTb. _` drule >> strip_tac >> qpat_assum `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> MEM _ _` drule >> simp[]) >> IMPS >> strip_tac >> qexists_tac `mk` >> simp[]) >>
qspec_then `L` mp_tac CL_Model_blockIdxFacts_of >> IMPS >> disch_then (qspecl_then [`FF`,`envI`,`mp'`] mp_tac) >> IMPS >> disch_then (qspecl_then [`q`,`isorts`,`isRec`,`ppsOf`] mp_tac) >> IMPS >> rpt (impl_tac >- (rpt strip_tac >> res_tac)) >> strip_tac >>
qspecl_then [`L`,`FF`,`envI`,`q`,`sortsss`,`mp'`,`isRec`] mp_tac blockDatum_pickOf >> IMPS >> rpt (impl_tac >- (rpt strip_tac >> res_tac)) >> strip_tac >>
sg `LENGTH (CL_BlockShape_memberCtors q) = CL_BlockShape_k q` >- simp[CL_BlockShape_memberCtors_def, CL_BlockShape_k_def] >>
sg `!c. c < CL_BlockShape_k q ==> oEL c (CL_BlockShape_memberCtors q) = SOME (CL_List_getD (CL_BlockShape_memberCtors q) c [])` >- (rpt strip_tac >> simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
sg `!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> c < CL_BlockShape_k q` >- (rpt strip_tac >> CCONTR_TAC >> qpat_x_assum `oEL _ _ = _` mp_tac >> simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
sg `!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q /\ CL_Env_findQ envI (FST ctor).name = NONE /\ CL_Expr_constsResolve envI (FST ctor).type` >- (
  rpt gen_tac >> strip_tac >> `c < CL_BlockShape_k q` by res_tac >> CVOF >>
  HF drule_all >> strip_tac >> first_x_assum drule >> strip_tac >> drule CL_direct_sum_ctor_typeWF >> simp[]) >>
qabbrev_tac `nf0 = \m j. if j < LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) m []) then CL_List_getD (CL_List_getD (FST (SND posKs)) m []) j CL_instInhabitedExpr else CL_Expr_bvar 0` >>
qabbrev_tac `pk0 = \m. (pkf m) with <| nf := nf0 m; absF := (\j psi. CL_Model_nfFieldsRead (FST mp') envI (q.nP + CL_BlockShape_k q) (SND (CL_List_getD (CL_List_getD (CL_BlockShape_memberCtors q) m []) j (CL_instInhabitedConstantVal, 0))) (nf0 m j) psi) |>` >>
sg `!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk0 c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr` >- (simp[Abbr`pk0`, Abbr`nf0`] >> rpt strip_tac >> fs[oEL_EQ_EL]) >>
sg `!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mp')
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk0 m).idxF j) ((pk0 m).dsF j) ((pk0 m).esF j) ((pk0 m).srcsF j)
          ((pk0 m).fvsPF j) ((pk0 m).xFvsF j) ((pk0 m).xrestF j)` >- (simp[Abbr`pk0`] >> rpt strip_tac >> res_tac) >>
sg `!c j ctor psi. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk0 c).absF j psi = CL_Model_nfFieldsRead (FST mp') envI (q.nP + CL_BlockShape_k q) (SND ctor) ((pk0 c).nf j) psi` >- (simp[Abbr`pk0`] >> rpt strip_tac >> simp[CL_List_getD_def, CL_Option_getD_def] >> simp[Abbr`nf0`] >> `j < LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) c [])` by fs[oEL_EQ_EL] >> simp[CL_List_getD_def, CL_Option_getD_def]) >>
sg `!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mp') cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mp') cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)` >- (rpt strip_tac >> res_tac) >>
sg `!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type /\ (FST ctor).levelParams = CL_BlockShape_lps q` >- (rpt gen_tac >> strip_tac >> res_tac >> simp[]) >>
sg `!t. t < CL_BlockShape_k q ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rho ==> CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf t psi))) rho` >- (rpt strip_tac >> qpat_assum `!m1 m2. _` (qspecl_then [`0`,`t`] mp_tac) >> simp[] >> metis_tac[]) >>
sg `!t. t < CL_BlockShape_k q ==> ?cv caps. CL_Env_findQ envI (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = CL_BlockShape_lps q` >- (
   rpt strip_tac >> CVOF >> res_tac >> fs[CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >> metis_tac[]) >>
qspecl_then [`L`,`envI`,`mp'`,`q`,`pk0`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_absRead >> IMPS >> strip_tac >>
qspecl_then [`L`,`envI`,`mp'`,`q`,`pk0`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_holeFacts >> IMPS >> strip_tac >>
qspecl_then [`L`,`envI`,`mp'`,`q`,`pk0`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_chains >> IMPS >> strip_tac >>
qspecl_then [`L`,`envI`,`mp'`,`q`,`pk0`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_acc >> IMPS >> impl_tac >- (qexists_tac `mk` >> simp[]) >> strip_tac >>
sg `!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> ~CL_Expr_occDeep (CL_BlockShape_memberNames q) cvTb.type` >- (
  rpt strip_tac >> qspecl_then [`env`,`CL_BlockShape_memberNames q`] mp_tac CL_Expr_occDeep_of_constsResolve >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `cvTb.type` mp_tac) >> impl_tac >- res_tac >> simp[]) >>
sg `!n. MEM n (CL_BlockShape_memberNames q) <=> ?cvTb. MEM cvTb (CL_BlockShape_formers q) /\ cvTb.name = n` >- (
  simp[CL_BlockShape_memberNames_def, CL_BlockShape_formers_def, MEM_MAP] >> metis_tac[]) >>
sg `!n. (!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> cvTb.name <> n) ==> CL_Env_findQ envI n = CL_Env_findQ env n` >- (
  rpt strip_tac >> qpat_assum `Abbrev (envI = _)` (fn th => REWRITE_TAC[REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
  irule CL_Semantics_consBlockInds_findQ_of_ne >> rpt strip_tac >> qpat_assum `!cvS. MEM cvS _ ==> ?cvTb. _` drule >> strip_tac >> res_tac >> fs[]) >>
sg `envI.tables = env.tables` >- (qpat_assum `Abbrev (envI = _)` (fn th => REWRITE_TAC[REWRITE_RULE[markerTheory.Abbrev_def] th]) >> simp[CL_Model_consBlockInds_tables]) >>
sg `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> ?cvS caps. CL_Env_findQ envI cvTb.name = SOME (CL_ConstantInfo_indInfo cvS caps) /\ (MEM cvTb.name CL_declinedAtDefinition ==> ?k bs s. CL_Expr_stripPis k cvS.type = SOME (bs, CL_Expr_sort s))` >- (
  rw[blockDatum_mem_oEL] >> qpat_assum `!j cvTb. oEL j _ = SOME cvTb ==> ?cvS. _` drule >> strip_tac >>
  qexists_tac `cvS` >> qexists_tac `CL_blockCapsAt q n isRec` >>
  `CL_Model_FormerDeclared L env (FST mp) cvS cvTb` by res_tac >>
  conj_tac >- (res_tac >> fs[]) >>
  strip_tac >> fs[CL_Model_FormerDeclared_def] >>
  qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> ?bs. CL_Expr_stripPis _ _ = _` drule >> strip_tac >>
  TRY (qpat_x_assum `~MEM _ CL_declinedAtDefinition` mp_tac >> simp[blockDatum_mem_oEL] >> disch_then (qspec_then `n'` mp_tac) >> simp[] >> NO_TAC) >>
  qexistsl_tac [`q.nP + CL_List_getD (CL_BlockShape_nIdxs q) n 0`, `bs`, `sOf n`] >> fs[]) >>
sg `CL_EnvWF env /\ CL_NatKinds env` >- (qpat_assum `CL_Model_EnvModel L env (FST mp)` (strip_assume_tac o REWRITE_RULE[CL_Model_EnvModel_def]) >> conj_tac >- first_assum ACCEPT_TAC >> irule CL_Verify_BasisPinnedTT_natKinds >> qexists_tac `FST mp` >> first_assum ACCEPT_TAC) >>
sg `!n c. CL_Env_findQ envI n = SOME c ==> CL_litShapeOk c` >- (
  rpt strip_tac >> Cases_on `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> cvTb.name <> n`
  >- (`CL_Env_findQ env n = SOME c` by (qpat_assum `!n. (!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> cvTb.name <> n) ==> _` (drule_then (fn th => fs[th]))) >>
      drule CL_Env_findQ_mem >> strip_tac >> qpat_assum `CL_EnvWF env` (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[CL_EnvWF_def]) >> disch_then drule >> simp[]) >>
  qpat_x_assum `~!cvTb. _` mp_tac >> simp[blockDatum_mem_oEL] >> strip_tac >>
  qpat_assum `!j cvTb. oEL j _ = SOME cvTb ==> ?cvS. _` drule >> strip_tac >>
  qpat_assum `!m cvS cvTa. oEL m _ = SOME cvS ==> oEL m _ = SOME cvTa ==> CL_Model_FormerDeclared L env _ _ _` drule_all >> strip_tac >>
  qpat_assum `!j cvS cvTa. oEL j _ = SOME cvS ==> oEL j _ = SOME cvTa ==> CL_Env_findQ envI _ = _ /\ _` drule_all >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >> fs[CL_Model_FormerDeclared_def, CL_LitShapeAt_def] >>
  qpat_x_assum `CL_ConstantInfo_indInfo _ _ = c` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `!c. CL_ConstantInfo_toConstantVal c = _ ==> _` irule >> EVAL_TAC) >>
sg `!n. MEM n (CL_BlockShape_memberNames q) ==> ~MEM n CL_reservedBasisNames` >- (
  qpat_assum `Abbrev (q.members = _)` (fn th => simp[CL_BlockShape_memberNames_def, MEM_MAP, REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> qpat_x_assum `MEM _ (CL_BlockShape_formers q)` (strip_assume_tac o REWRITE_RULE[blockDatum_mem_oEL]) >> res_tac) >>
sg `CL_WhnfNamesFree envI (CL_BlockShape_memberNames q)` >- (
  qspecl_then [`env`,`envI`] mp_tac CL_whnfNamesFree_formers >> IMPS >>
  disch_then (qspecl_then [`CL_BlockShape_formers q`,`CL_BlockShape_memberNames q`] mp_tac) >> IMPS >> simp[]) >>
qspecl_then [`L`,`envI`,`mp'`,`q`,`pk0`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_nfFacts >> IMPS >> strip_tac >>
sg `!c psi1 psi2. (!n. MEM n (CL_BlockShape_lps q) ==> psi1 n = psi2 n) ==> CL_Model_BlockData_cds (CL_Model_blockDataOf L q pk0 uOf ppsOf) c psi1 = CL_Model_BlockData_cds (CL_Model_blockDataOf L q pk0 uOf ppsOf) c psi2` >- (
  rpt strip_tac >> simp[CL_Model_BlockData_cds_def, bdo_fields] >> irule CL_Model_fixCtorDataList_congr >> rpt strip_tac >> simp[] >>
  `?ctor. oEL i (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor` by simp[oEL_THM] >>
  `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  qpat_assum `!m. m < CL_BlockShape_k q ==> !j ctor. _ ==> CL_Model_BlockCtorDataI L envI (FST mp') _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` drule >>
  disch_then drule >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> strip_tac >>
  qpat_x_assum `!psi1 psi2. _ ==> _ /\ _` (qspecl_then [`psi1`,`psi2`] mp_tac) >> (impl_tac >- (qpat_assum `!c j ctor. oEL j _ = SOME ctor ==> ~CL_Expr_hasFvar _ /\ _` drule >> simp[])) >> simp[]) >>
sg `!psi1 psi2. (!n. MEM n (CL_BlockShape_lps q) ==> psi1 n = psi2 n) ==> !c. ppsOf c psi1 = ppsOf c psi2` >- (
  rpt strip_tac >> Cases_on `oEL c (CL_BlockShape_formers q)` >- (res_tac >> simp[]) >>
  qpat_assum `!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerData L env _ _ _ _ _` (drule_then (strip_assume_tac o REWRITE_RULE[CL_Model_FormerData_def])) >>
  qpat_x_assum `!psi1 psi2. (!p. _) ==> _ /\ _` (qspecl_then [`psi1`,`psi2`] mp_tac) >>
  impl_tac >- (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> cvTa.levelParams = _` drule >> simp[]) >> simp[]) >>
sg `!c j. CL_Model_lpDefF (CL_BlockShape_lps q) ((pk0 c).nf j)` >- (
  rpt strip_tac >> Cases_on `j < LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) c [])`
  >- (`?ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor` by simp[oEL_THM] >> res_tac) >>
  simp[Abbr`pk0`, Abbr`nf0`] >> EVAL_TAC) >>
sg `!c j psi. (pk0 c).absF j psi = CL_Model_nfFieldsRead (FST mp') envI (q.nP + CL_BlockShape_k q) (SND (CL_List_getD (CL_List_getD (CL_BlockShape_memberCtors q) c []) j (CL_instInhabitedConstantVal, 0))) ((pk0 c).nf j) psi` >- simp[Abbr`pk0`] >>
sg `!psi1 psi2. (!n. MEM n (CL_BlockShape_lps q) ==> psi1 n = psi2 n) ==> CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi1 = CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi2` >- (
  rpt strip_tac >> irule CL_Model_LfpDatum_holeChains_congr >>
  simp[CL_Model_BlockData_toLfp_def, bdo_fields, CL_Model_BlockData_IdsM_def, CL_Model_BlockData_absF_def] >> rpt conj_tac >> rpt strip_tac >>
  FIRST [
   qspec_then `L` mp_tac CL_Model_nfFieldsRead_params >> simp[] >>
      qpat_assum `CL_Model_EnvModel L envI (FST mp')` (fn th => disch_then (mp_tac o C MATCH_MP th)) >> disch_then irule >> qexists_tac `CL_BlockShape_lps q` >> simp[] >> NO_TAC,
   simp[CL_Model_BlockData_absE_def, CL_Model_BlockData_Fss_def, CL_Model_BlockData_Ess_def] >> res_tac >> simp[] >> NO_TAC,
   res_tac >> simp[]]) >>
sg `!ms. MEM ms p0.members ==> CL_MemberDeclaredWF env ms` >- metis_tac[CL_MemberAt_declaredWF] >>
sg `!j psi. LENGTH (DROP q.nP (ppsOf j psi)) = CL_List_getD (CL_BlockShape_nIdxs q) j 0` >- (
  rpt strip_tac >> Cases_on `oEL j (CL_BlockShape_formers q)`
  >- (res_tac >> simp[] >> `~(j < CL_BlockShape_k q)` by (strip_tac >> qpat_x_assum `oEL _ _ = NONE` mp_tac >> simp[oEL_THM]) >>
      simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def, bshape_facts]) >>
  qpat_assum `!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerData L env _ _ _ _ _` (drule_then (strip_assume_tac o REWRITE_RULE[CL_Model_FormerData_def])) >> simp[]) >>
sg `!c psi. CL_Semantics_DomsBelow q.nP (DROP q.nP (ppsOf c psi))` >- (
  rpt strip_tac >> Cases_on `oEL c (CL_BlockShape_formers q)`
  >- (res_tac >> simp[] >> EVAL_TAC) >>
  qpat_assum `!m cvTa. oEL m (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerData L env _ _ _ _ _` (drule_then (strip_assume_tac o REWRITE_RULE[CL_Model_FormerData_def])) >>
  qspecl_then [`0`,`ppsOf c psi`,`q.nP`] mp_tac CL_Model_DomsBelow_drop >> simp[]) >>
qspec_then `L` mp_tac CL_Model_blockRealPass >> IMPS >> disch_then (qspecl_then [`env`,`mp`] mp_tac) >> IMPS >>
disch_then (qspecl_then [`FF`,`p0`,`isRec`,`CL_BlockShape_formers q`,`q`,`envI`,`ppsOf`,`sOf`,`uOf`,`\psi. CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi`] mp_tac) >>
BETA_TAC >> IMPS >>
(impl_tac >- (rpt strip_tac >> qpat_assum `!psi. (!rhop. _) /\ _` (qspec_then `psi` (mp_tac o CONJUNCT2)) >> simp[CL_Model_BlockData_N_def, bdo_fields] >> disch_then (qspec_then `c` mp_tac) >> simp[])) >>
(impl_tac >- (rpt gen_tac >> strip_tac >> conj_tac >- (rpt strip_tac >> qpat_assum `!j psi1 psi2. _ ==> uOf j psi1 = uOf j psi2` irule >> simp[]) >> res_tac)) >>
(impl_tac >- (rpt strip_tac >> simp[CL_Semantics_BlockIdxOk_def] >> rpt strip_tac >>
   `?cvTa. oEL c (CL_BlockShape_formers q) = SOME cvTa` by simp[oEL_THM] >>
   qpat_assum `!j cvTa. oEL j _ = SOME cvTa ==> !psi rhop. _ ==> CL_Semantics_IdxOk _ _ _ _` drule >> disch_then irule >>
   qpat_assum `!m1 m2. _` (qspecl_then [`j`,`c`] mp_tac) >> simp[] >> metis_tac[])) >>
(impl_tac >- (rpt strip_tac >>
   `CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf 0 psi))) rhop` by (qpat_assum `!m1 m2. _` (qspecl_then [`j`,`0`] mp_tac) >> simp[] >> metis_tac[]) >>
   qpat_assum `!psi. (!rhop. _) /\ _` (qspec_then `psi` (mp_tac o CONJUNCT1)) >> disch_then (qspec_then `rhop` mp_tac) >>
   SIMP_TAC (srw_ss()) [CL_Model_BlockData_N_def, bdo_fields, CL_Model_BlockData_params_def, CL_Model_BlockData_w_def, CL_Model_BlockData_IdsM_def] >>
   impl_tac >- first_assum ACCEPT_TAC >> simp[])) >>
disch_then (qx_choose_then `mpR` strip_assume_tac) >>
sg `!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> CL_Model_FormerInEnv L envI (FST mpR) cvTa (CL_blockCapsAt q j isRec) /\ !psi. FST mpR cvTa.name psi = CL_Semantics_blockTyG (CL_BlockShape_k q) (CL_Level_eval psi q.resSort) (\c. uOf c psi) (\c. DROP q.nP (ppsOf c psi)) (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi) (ppsOf j psi) j` >- (
  qspec_then `L` mp_tac CL_Model_formerInEnv_of >> IMPS >>
  disch_then (qspecl_then [`envI`,`FST mpR`] mp_tac) >> IMPS >>
  disch_then (qspecl_then [`MAP (\x. x.declared) p0.members`,`CL_BlockShape_formers q`,`\j. CL_blockCapsAt q j isRec`,`\j cvTa. !psi. FST mpR cvTa.name psi = CL_Semantics_blockTyG (CL_BlockShape_k q) (CL_Level_eval psi q.resSort) (\c. uOf c psi) (\c. DROP q.nP (ppsOf c psi)) (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi) (ppsOf j psi) j`] mp_tac) >>
  BETA_TAC >> IMPS >> disch_then ACCEPT_TAC) >>
qspecl_then [`L`,`FF`,`envI`,`q`,`sortsss`,`mpR`,`isRec`] mp_tac blockDatum_pickOf >> IMPS >> rpt (impl_tac >- (rpt strip_tac >> res_tac)) >> disch_then (qx_choose_then `pkfR` assume_tac) >>
qabbrev_tac `pk = \m. (pkfR m) with <| absF := (pk0 m).absF; nf := (pk0 m).nf |>` >>
sg `!m. m < CL_BlockShape_k q ==>
      !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==>
        CL_Model_BlockCtorDataI L envI (FST mpR)
          (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
          (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor)
          (CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort q.isProp q.large
          ((pk m).idxF j) ((pk m).dsF j) ((pk m).esF j) ((pk m).srcsF j)
          ((pk m).fvsPF j) ((pk m).xFvsF j) ((pk m).xrestF j)` >- (simp[Abbr`pk`] >> rpt strip_tac >> res_tac) >>
sg `!m. (pk m).absF = (pk0 m).absF /\ (pk m).nf = (pk0 m).nf` >- simp[Abbr`pk`] >>
sg `!n. ~MEM n (CL_BlockShape_memberNames q) ==> FST mp' n = FST mpR n` >- (
  rpt strip_tac >> `!cvTb. MEM cvTb (CL_BlockShape_formers q) ==> n <> cvTb.name` by (rpt strip_tac >> qpat_x_assum `~MEM n _` mp_tac >> simp[] >> qexists_tac `cvTb` >> simp[]) >>
  qpat_assum `!n. _ ==> FST mpR n = FST mp n` drule >> qpat_assum `!n. _ ==> FST mp' n = FST mp n` drule >> simp[]) >>
qspecl_then [`env`,`envI`] mp_tac CL_Model_blockMembers_notLit >> IMPS >> disch_then (qspecl_then [`CL_BlockShape_formers q`,`CL_BlockShape_memberNames q`] mp_tac) >> IMPS >> strip_tac >>
sg `!c j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).nf j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr` >- (rpt strip_tac >> simp[] >> res_tac) >>
sg `!c j ctor psi. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> (pk c).absF j psi = CL_Model_nfFieldsRead (FST mpR) envI (q.nP + CL_BlockShape_k q) (SND ctor) ((pk c).nf j) psi` >- (
  rpt strip_tac >> qpat_assum `!c j ctor. oEL j _ = SOME ctor ==> CL_Model_lpDefF _ _ /\ ~CL_Expr_nestOcc _ _ _ _` drule >> strip_tac >>
  `CL_List_getD (CL_List_getD (CL_BlockShape_memberCtors q) c []) j (CL_instInhabitedConstantVal,0) = ctor` by simp[CL_List_getD_def, CL_Option_getD_def] >>
  simp[] >> irule CL_Model_nfFieldsRead_agree >> qexists_tac `CL_BlockShape_memberNames q` >> rfs[]) >>
sg `!c cvTb. oEL c (CL_BlockShape_formers q) = SOME cvTb ==> CL_Model_FormerInEnv L envI (FST mpR) cvTb (CL_blockCapsAt q c isRec) /\ CL_Model_FormerData L envI (FST mpR) cvTb (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort (ppsOf c)` >- (rpt strip_tac >> res_tac) >>
qspecl_then [`L`,`envI`,`mpR`,`q`,`pk`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_absRead >> IMPS >> strip_tac >>
qspecl_then [`L`,`envI`,`mpR`,`q`,`pk`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_holeFacts >> IMPS >> strip_tac >>
sg `!c j ctor (psi:CL_Name -> num). oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor ==> CL_Model_BlockData_absE (CL_Model_blockDataOf L q (pk:num -> CL_Model_BlockMemberPick) uOf ppsOf) psi c j = CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi c j` >- (
  rpt strip_tac >> `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  qpat_assum `!c j ctor. _ ==> CL_Model_BlockAbsRead L envI (FST mp') _ _ _ _ _` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_BlockAbsRead_def, bdo_fields])) >>
  qpat_assum `!c j ctor. _ ==> CL_Model_BlockAbsRead L envI (FST mpR) _ _ _ _ _` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_BlockAbsRead_def, bdo_fields])) >>
  qpat_x_assum `CL_nestCanonCrest _ _ _ _ = SOME A'` mp_tac >> qpat_assum `CL_nestCanonCrest _ _ _ _ = SOME A` (fn th => REWRITE_TAC[th]) >> simp[] >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `!psi. ?abD. CL_Verify_denote (FST mpR) _ _ _ _ = _ /\ _` (qspec_then `psi` strip_assume_tac) >> qpat_x_assum `!psi. ?abD. CL_Verify_denote (FST mp') _ _ _ _ = _ /\ _` (qspec_then `psi` strip_assume_tac) >>
  qspecl_then [`CL_fueledOps CL_CheckMode_verified FF`,`envI`,`CL_Env_findQ envI`,`q`,`posKs`] mp_tac CL_Model_canonOcc_of_positivity >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`CL_Model_blockDataOf L q pk0 uOf ppsOf`,`CL_BlockShape_lps q`] mp_tac) >> SIMP_TAC (srw_ss()) [bdo_fields, bshape_facts] >>
  (impl_tac >- (rpt strip_tac >> qpat_assum `!c j ctor. oEL j _ = SOME ctor ==> ~CL_Expr_hasFvar _ /\ _` drule >> simp[])) >>
  disch_then drule_all >> strip_tac >>
  `A' = A` by (qpat_x_assum `CL_nestCanonCrest _ _ _ _ = SOME A'` mp_tac >> simp[]) >> BasicProvers.VAR_EQ_TAC >>
  `!pkX. (!m. m < CL_BlockShape_k q ==> !j ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==> LENGTH ((pkX m).esF j psi) = CL_List_getD (CL_BlockShape_nIdxs q) m 0) ==> LENGTH (CL_Model_BlockData_absE (CL_Model_blockDataOf L q pkX uOf ppsOf) psi c j) = CL_List_getD (CL_BlockShape_nIdxs q) c 0` by (
     rpt strip_tac >> simp[CL_Model_BlockData_absE_def, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def, bdo_fields] >>
     drule CL_Model_essOfR_fixCtorDataList_getD >> simp[] >> disch_then kall_tac >> res_tac) >>
  `LENGTH (CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi c j) = LENGTH (CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j)` by (
     qpat_assum `!pkX. _` (fn th => MP_TAC (Q.SPEC `pk0` th) >> MP_TAC (Q.SPEC `pk` th)) >>
     (impl_tac >- (rpt strip_tac >> qpat_assum `!m. m < CL_BlockShape_k q ==> !j ctor. _ ==> CL_Model_BlockCtorDataI L envI (FST mpR) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> strip_tac >> simp[])) >>
     strip_tac >>
     (impl_tac >- (rpt strip_tac >> qpat_assum `!m. m < CL_BlockShape_k q ==> !j ctor. _ ==> CL_Model_BlockCtorDataI L envI (FST mp') _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (drule_then drule) >> disch_then (mp_tac o MATCH_MP bcdi_proj) >> strip_tac >> simp[])) >>
     simp[]) >>
  qspecl_then [`FST mp'`,`FST mpR`,`envI`,`CL_BlockShape_memberNames q`,`A`,`q.nP + CL_BlockShape_k q`,`psi`,`abD'`,`abD`,`CL_Term_Term_bvar (SND ctor + (CL_BlockShape_k q - 1 - c))`,`CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk0 uOf ppsOf) psi c j`,`CL_Model_BlockData_absE (CL_Model_blockDataOf L q pk uOf ppsOf) psi c j`] mp_tac blockDatum_resultIndices_agree >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- simp[]) >> rpt (impl_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
sg `!psi. CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk uOf ppsOf)) psi = CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L q pk0 uOf ppsOf)) psi` >- (
  gen_tac >> irule CL_Model_LfpDatum_holeChains_congr >>
  SIMP_TAC (srw_ss()) [CL_Model_BlockData_toLfp_def, bdo_fields, CL_Model_BlockData_IdsM_def, CL_Model_BlockData_absF_def] >> rpt strip_tac >> TRY (simp[] >> NO_TAC) >>
  Cases_on `j < LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) c [])`
  >- (`?ctor. oEL j (CL_List_getD (CL_BlockShape_memberCtors q) c []) = SOME ctor` by simp[oEL_THM] >> res_tac >> simp[]) >>
  simp[CL_Model_BlockData_absE_def, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def, bdo_fields] >>
  `!X:CL_Term_Term list list. LENGTH X = LENGTH (CL_List_getD (CL_BlockShape_memberCtors q) c []) ==> CL_List_getD X j [] = []` by (rpt strip_tac >> irule CL_Model_getD_of_le >> simp[]) >>
  simp[CL_Model_essOfR_length, CL_Model_fixCtorDataList_length]) >>
sg `CL_Model_BlockCtorsCore L envI (FST mpR) (CL_Model_blockDataOf L q pk uOf ppsOf) (CL_BlockShape_lps q) (CL_BlockShape_formers q) q isRec (CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf)) 0` >- (
  simp[CL_Model_BlockCtorsCore_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt conj_tac >>
      FIRST [res_tac >> NO_TAC,
        qpat_assum `Abbrev (envI = _)` (fn th => REWRITE_TAC[REWRITE_RULE[markerTheory.Abbrev_def] th]) >> irule CL_Model_consBlockInds_constsResolve >> res_tac >> NO_TAC,
        gen_tac >> qpat_assum `!j cvTa. oEL j _ = SOME cvTa ==> CL_Model_FormerInEnv L envI (FST mpR) _ _ /\ _` drule >> strip_tac >> simp[] >>
          simp[CL_Model_blockLeafH_def, bdo_fields, CL_Model_BlockData_w_def, CL_Model_BlockData_IdsM_def] >> NO_TAC,
        simp[bdo_fields, CL_Model_BlockData_nIdxAt_def] >> res_tac]) >>
  simp[bdo_fields, CL_Model_BlockData_memberName_def, CL_Model_BlockData_nIdxAt_def] >> rpt gen_tac >> strip_tac >>
  `c < CL_BlockShape_k q` by (drule bshape_ctorLt >> simp[]) >>
  `CL_Model_BlockCtorDataI L envI (FST mpR) (CL_List_getD (CL_BlockShape_memberNames q) c CL_Name_anonymous) (CL_BlockShape_lps q) (FST ctor) q.nP (SND ctor) (CL_List_getD (CL_BlockShape_nIdxs q) c 0) q.resSort q.isProp q.large ((pk c).idxF j) ((pk c).dsF j) ((pk c).esF j) ((pk c).srcsF j) ((pk c).fvsPF j) ((pk c).xFvsF j) ((pk c).xrestF j)` by res_tac >>
  `CL_Expr_constsResolve envI (FST ctor).type` by res_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  FIRST [rpt strip_tac >> qspec_then `L` mp_tac CL_Model_BlockCtorDataI_idxArgs_resolve >> simp[] >>
      disch_then (qspecl_then [`envI`,`FST mpR`] mp_tac) >> simp[] >> disch_then drule >> disch_then drule >> simp[] >> NO_TAC,
    qpat_assum `!c j ctor. _ ==> CL_Model_BlockAbsRead L envI (FST mpR) _ _ _ _ _` drule >> simp[]]) >>
sg `!j cvTa. oEL j (CL_BlockShape_formers q) = SOME cvTa ==> !psi. ?B. FST mpR cvTa.name psi = CL_Semantics_mkLamsAV (ppsOf j psi) B` >- (
  rpt strip_tac >> qpat_assum `!j cvTa. oEL j _ = SOME cvTa ==> CL_Model_FormerInEnv L envI (FST mpR) _ _ /\ !psi. _` drule >> strip_tac >>
  qpat_x_assum `!psi. FST mpR _ _ = _` (fn th => REWRITE_TAC[th, CL_Semantics_blockTyG_def]) >> rpt (pop_assum kall_tac) >> metis_tac[]) >>
qspecl_then [`L`,`FF`,`envI`,`q`,`sortsss`,`mpR`,`pk`,`ppsOf`] mp_tac bdo_frames >> IMPS0 >>
(impl_tac >- (qpat_assum `Abbrev (q.isProp <=> _)` (ACCEPT_TAC o REWRITE_RULE[markerTheory.Abbrev_def]))) >> IMPS0 >> strip_tac >>
sg `!t. t < CL_BlockShape_k q ==> !psi. FST mpR (CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous) psi = CL_Model_blockLeafH (CL_Model_blockDataOf L q pk uOf ppsOf) t psi` >- (
  rpt strip_tac >> `?cvTb. oEL t (CL_BlockShape_formers q) = SOME cvTb` by simp[oEL_THM] >>
  qpat_assum `CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE[CL_Model_BlockCtorsCore_def]) >> disch_then drule >> strip_tac >>
  `cvTb.name = CL_List_getD (CL_BlockShape_memberNames q) t CL_Name_anonymous` by (qpat_assum `!m cvTa. oEL m _ = SOME cvTa ==> cvTa.name = _` drule >> simp[]) >>
  qpat_x_assum `!psi. FST mpR cvTb.name psi = _` (qspec_then `psi` mp_tac) >> qpat_x_assum `cvTb.name = _` (fn th => REWRITE_TAC[th]) >> simp[]) >>
qspecl_then [`L`,`envI`,`mpR`,`q`,`pk`,`uOf`,`ppsOf`,`FF`,`posKs`,`isRec`] mp_tac bdo_declShapes >> IMPS0 >> strip_tac >>
sg `!m j ctor. m < CL_BlockShape_k q ==> oEL j (CL_List_getD (CL_BlockShape_memberCtors q) m []) = SOME ctor ==> IS_SOME (CL_Expr_stripPis (q.nP + SND ctor) (FST ctor).type)` >- (
  rpt strip_tac >> `?cvTb. oEL m (CL_BlockShape_formers q) = SOME cvTb` by simp[oEL_THM] >> HF drule_all >> strip_tac >> first_x_assum drule >> strip_tac >> simp[]) >>
qspecl_then [`L`,`q`,`pk`,`pk0`,`uOf`,`ppsOf`,`mpR`,`envI`,`FF`,`isRec`,`sortsss`] mp_tac bdo_stage >> IMPS0 >> strip_tac >>
qspecl_then [`L`,`q`,`pk`,`uOf`,`ppsOf`,`mpR`,`envI`,`FF`,`isRec`,`sortsss`,`sOf`] mp_tac bdo_tables >> IMPS0 >>
(impl_tac >- (qpat_assum `Abbrev (q.isProp <=> _)` (ACCEPT_TAC o REWRITE_RULE[markerTheory.Abbrev_def]))) >> IMPS0 >> strip_tac >>
qexistsl_tac [`pk`,`uOf`,`ppsOf`,`mpR`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
>- (irule bdo_namesOk >> simp[] >> first_assum ACCEPT_TAC)
>- (simp[bdo_fields] >> rpt strip_tac >> qpat_assum `!c j ctor. oEL j _ = SOME ctor ==> ~CL_Expr_hasFvar _ /\ _ /\ _ /\ CL_Env_findQ _ _ = NONE /\ _` drule >> simp[])
>- (simp[bdo_fields] >> rpt strip_tac >> qpat_assum `!c j ctor. oEL j _ = SOME ctor ==> (pk c).nf j = _` drule >> simp[])
QED
