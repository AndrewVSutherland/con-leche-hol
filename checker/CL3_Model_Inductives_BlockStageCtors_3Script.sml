Theory CL3_Model_Inductives_BlockStageCtors_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Semantics_Sat CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CLT_Verify_Denote_VClosed CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Kernel_Level CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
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
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Semantics_Interp_1 CL3_SetModel_TaggedSum_1 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_BlockCtorsLoop_1
  CL3_Model_Inductives_BlockCtorsLoop_2 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Semantics_Inductives_BlockConsFind_1
  CL3_Model_Inductives_BlockHoleFold_1 CL3_Model_Inductives_BlockHoleFold_2
  CL3_Model_Inductives_BlockHoleFold_3 CL3_Model_Inductives_BlockHoleFold_4
  CL3_Model_Inductives_BlockHoleFold_5 CL3_Model_Inductives_BlockHoleFold_6 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


Triviality stage_fss_mem:
  !nP dsF esF psi cs Fs.
    MEM Fs (CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi cs 0)) ==>
    ?j ctor. oEL j cs = SOME ctor /\ Fs = DROP nP (dsF j psi)
Proof
  rpt gen_tac >> simp[CL_Model_fssOf_def, MEM_MAP] >>
  disch_then (qx_choose_then `cd` strip_assume_tac) >>
  `?j. oEL j (CL_Model_ctorDataList dsF esF psi cs 0) = SOME cd` by
    (fs[MEM_EL] >> metis_tac[oEL_EQ_EL]) >>
  pop_assum mp_tac >> simp[CL_Model_ctorDataList_getElemQ] >>
  Cases_on `oEL j cs` >> simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

(* Lean: ConLeche.Model.stageBlockCtorsAt  Model_Inductives_BlockStageCtors.lean:232 *)
Theorem CL_Model_stageBlockCtorsAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formersAll:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (envI:CL_Env) (env:CL_Env) (m:num) (cvTa:CL_ConstantVal).
       CL_Model_BlockNamesOk d formersAll ==>
       CL_Model_BlockCtorsStage L FF d lps formersAll p1 isRec A envI ==>
       m < d.k ==>
       oEL m formersAll = SOME cvTa ==>
       (!(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          CL_Model_BlockCtorsCore L env (FST mp) d lps formersAll p1 isRec A m ==>
          (!(c:num).
             m <= c ==>
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ env (FST ctor).name = NONE)) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L
                (CL_consSumCtors d.nP (CL_Model_BlockData_memberName d m) (d.ctorsM m) env)
                (FST mp') /\
              CL_Model_EnvModelM L
                (CL_consSumCtors d.nP (CL_Model_BlockData_memberName d m) (d.ctorsM m) env)
                (FST mp')
                (SND mp')) /\
             CL_Model_BlockCtorsCore L
               (CL_consSumCtors d.nP (CL_Model_BlockData_memberName d m) (d.ctorsM m) env)
               (FST mp')
               d
               lps
               formersAll
               p1
               isRec
               A
               (m + 1) /\
             (!(c:num).
                m + 1 <= c ==>
                (!(j:num) (ctor:CL_ConstantVal # num).
                   oEL j (d.ctorsM c) = SOME ctor ==>
                   CL_Env_findQ (CL_consSumCtors d.nP (CL_Model_BlockData_memberName d m) (d.ctorsM m) env)
                     (FST ctor).name =
                     NONE)) /\
             (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mp' n = FST mp n))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_assum `CL_Model_BlockNamesOk _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockNamesOk_def]) >>
  qpat_assum `CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
  qpat_assum `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsStage_def]) >>
  qpat_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  `CL_Model_BlockHoleFacts L env (FST mp) d lps` by
    (qspecl_then [`L`] mp_tac CL_Model_blockHoleFacts_of_stage >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`FF`, `env`, `envI`, `FST mp`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`d`, `lps`, `formersAll`, `p1`, `isRec`, `A`, `m`] mp_tac) >>
     simp[] >> decide_tac) >>
  `CL_Model_BlockData_memberName d m = cvTa.name` by (first_x_assum irule >> asm_rewrite_tac[]) >>
  qpat_assum `!m cvTa. m < _ ==> _ ==> ?cs sortss. _`
    (qspecl_then [`m`, `cvTa`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `ctors` (qx_choose_then `sortss` assume_tac)) >>
  qpat_assum `!c cvTb. oEL c formersAll = SOME cvTb ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _`
    (qspecl_then [`m`, `cvTa`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
  `!c. c < d.k ==> ?cv. oEL c formersAll = SOME cv` by simp[oEL_THM] >>
  `!c psi. c < d.k ==> CL_Term_Term_bvarsBelow 0 (A c psi)` by
    (rpt strip_tac >> qpat_assum `!c. c < _ ==> ?cv. _` (qspec_then `c` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choose_then `cv` assume_tac) >>
     qpat_assum `!c cvTb. oEL c formersAll = SOME cvTb ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _`
       (qspecl_then [`c`, `cv`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     qpat_assum `CL_Model_EnvModel L env (FST mp)`
       (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]) >>
     qpat_assum `!psi. FST mp cv.name psi = A c psi`
       (qspec_then `psi` (PURE_REWRITE_TAC o single o GSYM)) >> simp[]) >>
  `!c psi. c < d.k ==> FST mp (CL_Model_BlockData_memberName d c) psi = A c psi` by
    (rpt strip_tac >> qpat_assum `!c. c < _ ==> ?cv. _` (qspec_then `c` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choose_then `cv` assume_tac) >>
     qpat_assum `!c cvTb. oEL c formersAll = SOME cvTb ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _`
       (qspecl_then [`c`, `cv`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     qpat_assum `!c cvTb. oEL c formersAll = SOME cvTb ==> CL_Model_BlockData_memberName d c = cvTb.name`
       (qspecl_then [`c`, `cv`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `!psi. FST mp cv.name psi = A c psi` (qspec_then `psi` ACCEPT_TAC)) >>
  `!psi. CL_Model_BlockData_Fss d m psi = CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0)` by
    simp[CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def, CL_Model_fssOfR_fixCtorDataList] >>
  `!psi. CL_Model_BlockData_Ess d m psi = CL_Model_essOf (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0)` by
    simp[CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def, CL_Model_essOfR_fixCtorDataList] >>
  `!j ctor. oEL j (d.ctorsM m) = SOME ctor ==>
     CL_Model_CtorDataI L env (FST mp) (CL_Model_BlockData_memberName d m) lps (FST ctor)
       d.nP (SND ctor) (CL_Model_BlockData_nIdxAt d m) d.resSort d.isProp d.large
       (d.idxF m j) (d.dsF m j) (d.esF m j) (d.srcsF m j)` by
    (rpt strip_tac >>
     qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Expr_constsResolve _ _ /\ _`
       (qspecl_then [`m`, `j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [CL_Model_BlockCtorDataI_def] o
       CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) >>
  `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==>
       (CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho <=>
        CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m j psi))) rho)` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!m. m < d.k ==> !j ctor. _ ==> (!psi rho. _ <=> _) /\ _`
       (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`psi`, `rho`] ACCEPT_TAC o CONJUNCT1)) >>
  `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==>
       CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m j psi))) rho ==>
       CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi) rho (DROP d.nP (d.dsF m j psi)) /\
       (!bs. CL_Semantics_SpineFit L rho (DROP d.nP (d.dsF m j psi)) bs ==>
        CL_Semantics_SpineFit L rho (CL_Model_BlockData_IdsM d m psi)
          (CL_Semantics_idxValsAt L rho (d.esF m j psi) bs))` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!m. m < d.k ==> !j ctor. _ ==> (!psi rho. _ <=> _) /\ _`
       (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`psi`, `rho`] ACCEPT_TAC o CONJUNCT2)) >>
  `!j ctor psi rho bs. oEL j (d.ctorsM m) = SOME ctor ==>
    CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho ==>
    CL_Semantics_SpineFit L rho (DROP d.nP (d.dsF m j psi)) bs ==>
    CL_Semantics_interp L (CL_Semantics_consList bs rho)
      (CL_Term_Term_mkAppN (A m psi) (CL_Model_paramBvars d.nP (SND ctor) ++ d.esF m j psi)) =
    CL_SetTheory_Tower_sumSet L (CL_Level_eval psi d.resSort)
      (CL_Semantics_sumFibre L (CL_Level_eval psi d.resSort)
        (CL_Semantics_consList (CL_Semantics_idxValsAt L rho (d.esF m j psi) bs) rho)
        (CL_Semantics_rChains (CL_Model_BlockData_nIdxAt d m) (CL_Model_BlockData_nIdxAt d m)
          (CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0))
          (CL_Model_essOf (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0))))` by
    (rpt gen_tac >> rpt disch_tac >>
     `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho` by
       (simp[CL_Model_BlockData_params_def] >>
        qpat_assum `!m. m < d.k ==> !psi rhop. CL_Semantics_Sat _ _ _ ==> !c. _`
          (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `0` mp_tac) >> simp[] >> decide_tac) >>
     `CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m j psi))) rho` by
       (qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> (_ <=> _)`
         (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (fn th => irule (iffLR th)) >> asm_rewrite_tac[]) >>
     `CL_Semantics_SpineFit L rho (CL_Model_BlockData_IdsM d m psi)
         (CL_Semantics_idxValsAt L rho (d.esF m j psi) bs)` by
       (qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> _ ==> CL_Semantics_FieldsOkB _ _ _ _ /\ _`
         (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `bs` irule o CONJUNCT2) >> asm_rewrite_tac[]) >>
     `LENGTH bs = SND ctor` by
       (qspecl_then [`L`] mp_tac CL_Semantics_SpineFit_length_eq >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`DROP d.nP (d.dsF m j psi)`, `rho`, `bs`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_tac >>
        qpat_assum `!j ctor. oEL j (d.ctorsM m) = SOME ctor ==> CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >> simp[LENGTH_DROP]) >>
     `CL_Semantics_interp L (CL_Semantics_consList bs rho) (A m psi) =
       CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rho) (A m psi)` by
       (irule CL_Semantics_interp_closed >> simp[]) >>
     `MAP (CL_Semantics_interp L (CL_Semantics_consList bs rho))
        (CL_Model_paramBvars d.nP (SND ctor)) = CL_Semantics_frameIdx d.nP rho` by
       (PURE_REWRITE_TAC[CL_Model_paramBvars_eq_paramBvarsAt, CL_Semantics_frameIdx_eq_reverse_map] >>
        irule CL_Model_map_paramBvarsAt_interp >>
        qpat_assum `LENGTH bs = SND ctor` (fn th => PURE_REWRITE_TAC[GSYM th, CL_Semantics_consList_apply_add]) >> asm_rewrite_tac[]) >>
     simp[CL_Semantics_interp_mkAppN_foldl, MAP_APPEND] >>
     PURE_REWRITE_TAC[GSYM CL_Semantics_idxValsAt_def] >>
     qspecl_then [`L`] mp_tac CL_Model_blockHoleFold >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`d`, `lps`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`A`, `psi`] mp_tac) >>
     impl_tac >- (rpt strip_tac >> first_x_assum ACCEPT_TAC ORELSE asm_rewrite_tac[]) >>
     disch_then (qspec_then `rho` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >- (rpt strip_tac >> simp[]) >>
     impl_tac >-
       (qpat_assum `!m. m < d.k ==> !psi rhop. _ ==> CL_Semantics_BlockIdxOk _ _ _ _ _`
          (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then (qspecl_then [`psi`, `rho`] mp_tac) >> simp[]) >>
     impl_tac >- (first_x_assum irule >> asm_rewrite_tac[]) >>
     impl_tac >-
       (qpat_assum `!psi rhop. _ ==> CL_SetTheory_AccW _ _ _ _ _ /\ _`
          (qspecl_then [`psi`, `rho`] mp_tac) >> simp[]) >>
     disch_then (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >-
       (qspecl_then [`L`] mp_tac CL_Model_blockOverride >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`d`, `lps`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`A`, `psi`] mp_tac) >> impl_tac >- simp[] >>
        disch_then (qspec_then `rho` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `m` mp_tac) >> simp[CL_Model_BlockData_N_def]) >>
     disch_then (qspec_then `CL_Semantics_idxValsAt L rho (d.esF m j psi) bs` mp_tac) >>
     simp[CL_Model_BlockData_w_def]) >>
  `!psi1 psi2. (!q. MEM q lps ==> psi1 q = psi2 q) ==>
      CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi1 (d.ctorsM m) 0) =
      CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi2 (d.ctorsM m) 0)` by
    (rpt strip_tac >> AP_TERM_TAC >> irule CL_Model_ctorDataList_params >>
     PURE_REWRITE_TAC [ADD_CLAUSES] >> gen_tac >> disch_tac >>
     `(FST (EL i (d.ctorsM m))).levelParams = lps` by
       (qpat_assum `!m. m < d.k ==> !ctor. MEM ctor (d.ctorsM m) ==> (FST ctor).levelParams = lps`
         (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `EL i (d.ctorsM m)` mp_tac) >> simp[EL_MEM]) >>
     qpat_assum `!j ctor. oEL j (d.ctorsM m) = SOME ctor ==> CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`i`, `EL i (d.ctorsM m)`] mp_tac) >> impl_tac >- simp[oEL_EQ_EL] >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >>
     qpat_assum `!psi1 psi2. _ ==> d.dsF m i psi1 = _ /\ _`
       (qspecl_then [`psi1`, `psi2`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then ACCEPT_TAC) >>
  `!psi Fs. MEM Fs (CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0)) ==>
       CL_Semantics_DomsBelow d.nP Fs` by
    (rpt gen_tac >> disch_tac >> drule stage_fss_mem >>
     disch_then (qx_choose_then `j` (qx_choose_then `ctor` strip_assume_tac)) >>
     qpat_assum `!j ctor. oEL j (d.ctorsM m) = SOME ctor ==> CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >>
     qspecl_then [`0`, `d.dsF m j psi`, `d.nP`] mp_tac CL_Model_DomsBelow_drop >> simp[]) >>
  `!psi rho. CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho ==>
       CL_Semantics_SumFieldsOkB L (CL_Level_eval psi d.resSort) rho
         (CL_Model_fssOf d.nP (CL_Model_ctorDataList (d.dsF m) (d.esF m) psi (d.ctorsM m) 0))` by
    (rpt gen_tac >> disch_tac >> simp[CL_Semantics_SumFieldsOkB_def] >>
     gen_tac >> disch_tac >> drule stage_fss_mem >>
     disch_then (qx_choose_then `j` (qx_choose_then `ctor` strip_assume_tac)) >>
     qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> _ ==> CL_Semantics_FieldsOkB _ _ _ _ /\ _`
       (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >-
       (qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> (_ <=> _)`
         (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (irule o iffLR) >> asm_rewrite_tac[]) >>
     disch_then (mp_tac o CONJUNCT1) >> simp[CL_Model_BlockData_w_def]) >>
  qspecl_then [`L`, `FF`, `CL_Model_BlockData_memberName d m`, `lps`, `d.nP`,
    `CL_Model_BlockData_nIdxAt d m`, `d.resSort`, `d.isProp`, `d.large`, `envI`, `envI`, `cvTa`,
    `ctors`, `d.ctorsM m`, `sortss`, `cvS`] mp_tac CL_Model_blockCtorsLoop >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- (first_x_assum irule >> simp[]) >>
  impl_tac >-
    (qpat_assum `!m cvTa. m < d.k ==> _ ==> cvTa.levelParams = lps`
      (qspecl_then [`m`, `cvTa`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  impl_tac >-
    (qpat_assum `!m. m < d.k ==> !ctor. MEM ctor (d.ctorsM m) ==> (FST ctor).levelParams = lps`
      (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  impl_tac >-
    (qpat_assum `!m. m < d.k ==> !ctor. MEM ctor (d.ctorsM m) ==> ~MEM _ CL_reservedBasisNames`
      (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`d.ppsM m`, `d.idxF m`, `d.dsF m`, `d.esF m`, `d.srcsF m`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >-
    (rpt (gen_tac ORELSE disch_tac) >>
     qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> (_ <=> _)`
       (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >-
    (rpt (gen_tac ORELSE disch_tac) >>
     qpat_assum `!j ctor psi rho. oEL j (d.ctorsM m) = SOME ctor ==> _ ==> CL_Semantics_FieldsOkB _ _ _ _ /\ _`
       (qspecl_then [`j`, `ctor`, `psi`, `rho`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `bs` mp_tac o CONJUNCT2) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (ACCEPT_TAC o REWRITE_RULE [CL_Model_BlockData_IdsM_def])) >>
  disch_then (qspec_then
    `\en av. CL_Model_BlockCtorsCore L en av d lps formersAll p1 isRec A m /\
       !n. IS_SOME (CL_Env_findQ env n) ==> av n = FST mp n /\ IS_SOME (CL_Env_findQ en n)` mp_tac) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac >-
    (rpt gen_tac >> rpt disch_tac >> qpat_x_assum `_ /\ (!n. IS_SOME _ ==> _)` strip_assume_tac >>
     conj_tac >-
       (qspecl_then [`L`] mp_tac CL_Model_BlockCtorsCore_cons >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`CL_Model_BlockData_memberName d m`, `env'`, `m'`] mp_tac) >>
        impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`d`, `lps`, `formersAll`, `p1`, `isRec`, `A`, `m`] mp_tac) >>
        impl_tac >- asm_rewrite_tac[] >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`ctor`, `A'`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `mC` mp_tac) >> asm_rewrite_tac[]) >>
     gen_tac >> disch_tac >>
     qpat_assum `!n. IS_SOME (CL_Env_findQ env n) ==> m' n = _ /\ _` (qspec_then `n` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     `n <> (FST ctor).name` by
       (disch_then SUBST_ALL_TAC >>
        qpat_assum `CL_Env_findQ env' (FST ctor).name = NONE` (fn he =>
          qpat_assum `IS_SOME (CL_Env_findQ env' (FST ctor).name)`
            (CONTR_TAC o REWRITE_RULE [he, IS_SOME_DEF]))) >>
     conj_tac >- simp[CL_Verify_acvalWith_ne] >>
     qspecl_then [`CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d m)`,
       `env'`, `n`] mp_tac CL_Env_findQ_cons_of_isSome >>
     simp[CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  disch_then (qspecl_then [`CL_blockCapsAt p1 m isRec`, `A m`] mp_tac) >>
  impl_tac >-
    (rpt (gen_tac ORELSE disch_tac) >>
     qpat_assum `!j ctor psi rho bs. _ ==> _ ==> _ ==> CL_Semantics_interp _ _ _ = _`
       (qspecl_then [`j`, `ctor`, `psi`, `rho`, `bs`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> impl_tac >- asm_rewrite_tac[] >> impl_tac >- asm_rewrite_tac[] >>
     disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`d.ctorsM m`, `0`, `env`, `mp`] mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >> impl_tac >- simp[] >>
  impl_tac >- asm_rewrite_tac[] >> impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >-
    (qpat_assum `CL_Model_BlockData_memberName d m = cvTa.name` (fn th => PURE_REWRITE_TAC [th]) >>
     first_x_assum ACCEPT_TAC) >>
  impl_tac >- simp[CL_Model_ConsedAt_def] >>
  impl_tac >-
    (PURE_REWRITE_TAC[CL_Model_PendingAt_def] >> rpt (gen_tac ORELSE disch_tac) >>
     qpat_assum `!c. m <= c ==> !j ctor. oEL j (d.ctorsM c) = SOME ctor ==> _`
       (qspec_then `m` mp_tac) >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`i`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_tac >>
     conj_tac >- first_x_assum ACCEPT_TAC >>
     qpat_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Expr_constsResolve _ _ /\ _`
       (qspecl_then [`m`, `i`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorDataI_def]) >>
     rpt conj_tac >> first_x_assum ACCEPT_TAC) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `res` strip_assume_tac) >>
  qexists_tac `res` >>
  conj_tac >- simp[] >>
  conj_tac >-
    (qpat_assum `CL_Model_BlockCtorsCore L _ (FST res) d lps formersAll p1 isRec A m`
       (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
     PURE_REWRITE_TAC [CL_Model_BlockCtorsCore_def] >>
     conj_tac >- first_x_assum ACCEPT_TAC >>
     conj_tac >- first_x_assum ACCEPT_TAC >>
     rpt (gen_tac ORELSE disch_tac) >>
     Cases_on `c < m` >-
       (qpat_assum `!c. c < m ==> !j ctor. _ ==> _ /\ _ /\ (!psi. FST res _ _ = _)`
         (qspec_then `c` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then ACCEPT_TAC) >>
     `c = m` by decide_tac >> pop_assum SUBST_ALL_TAC >>
     qpat_assum `CL_Model_ConsedAt _ _ (FST res) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_Model_ConsedAt_def]) >>
     disch_then (qspecl_then [`j`, `ctor`] mp_tac) >>
     impl_tac >- (qpat_assum `oEL j (d.ctorsM m) = SOME ctor` (mp_tac o REWRITE_RULE [oEL_EQ_EL]) >> simp[]) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_CtorFactsAt_def]) >>
     conj_tac >- first_x_assum ACCEPT_TAC >> conj_tac >- first_x_assum ACCEPT_TAC >>
     qpat_assum `!psi. CL_Model_BlockData_Fss d m psi = _` (fn th =>
       PURE_REWRITE_TAC [th, CL_Model_BlockData_w_def]) >> first_x_assum ACCEPT_TAC) >>
  conj_tac >-
    (rpt (gen_tac ORELSE disch_tac) >>
     `~MEM (FST ctor).name (MAP (\x. (FST x).name) (d.ctorsM m))` by
       (qpat_assum `!m. m < d.k ==> !c. c <> m ==> !j cB. _`
          (qspec_then `m` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `c` mp_tac) >> impl_tac >- decide_tac >>
        disch_then (qspecl_then [`j`, `ctor`] mp_tac) >> simp[]) >>
     qspecl_then [`d.nP`, `CL_Model_BlockData_memberName d m`, `(FST ctor).name`,
       `d.ctorsM m`, `env`] mp_tac CL_Semantics_consSumCtors_findQ_of_not_mem >>
     impl_tac >- asm_rewrite_tac[] >> disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `!c. m <= c ==> !j ctor. oEL j (d.ctorsM c) = SOME ctor ==> _`
       (qspec_then `c` mp_tac) >> impl_tac >- decide_tac >>
     disch_then (qspecl_then [`j`, `ctor`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!n. IS_SOME (CL_Env_findQ env n) ==> FST res n = _ /\ _`
    (qspec_then `n` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> disch_then (ACCEPT_TAC o CONJUNCT1)
QED
