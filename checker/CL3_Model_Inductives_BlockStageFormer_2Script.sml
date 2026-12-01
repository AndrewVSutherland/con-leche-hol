Theory CL3_Model_Inductives_BlockStageFormer_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CL_Semantics_Tower_TowerKit_1 CL_Model_OpenedCtx_1 CLT_Term_Syntax CLT_Semantics_Interp
  CL_Semantics_Sat_1 CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Currency CLT_SetTheory_Derive_TypeU CLT3_Kernel_Level CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape CL_Kernel_ExprOps_1 CLT3_Kernel_CoreDefs
  CLT_Verify_Denote_VClosed CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Verify_Denote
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
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Model_IndTele_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Model_IndCons_1 CL3_Model_IndCons_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Inductives_BlockStageFormer_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockLeafWalks  Model_Inductives_BlockStageFormer.lean:82 *)
Theorem CL_Model_blockLeafWalks:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (nP:num) (nIdx:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (pps:CL_Term_Term list) (w:num).
       LENGTH pps = nP + nIdx ==>
       (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV pps (CL_Term_Term_sort w))) ==>
       (!(mm:num).
          Idss mm = DROP nP pps ==>
          (!(rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP pps)) rhop ==> CL_Semantics_BlockIdxOk L k uf rhop Idss) ==>
          (!(rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP pps)) rhop ==>
             CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs) ==>
          (!(rho:num -> 'V). CL_Semantics_ParamsOkG L k w rho uf Idss Chs mm pps)))
Proof
  rpt strip_tac >>
  `CL_Model_PiTeleAV (nP+nIdx)
     (CL_Semantics_mkPisAV pps (CL_Term_Term_sort w)) (REVERSE pps) (CL_Term_Term_sort w)` by
    (irule CL_Model_piTeleAV_of_stripPisAV >>
     qspecl_then [`pps`,`CL_Term_Term_sort w`] mp_tac CL_Model_stripPisAV_mkPisAV >>
     asm_rewrite_tac []) >>
  `!r. CL_Semantics_Sat L (REVERSE pps) r ==>
       CL_Semantics_BlockBaseG L k w r uf Idss Chs mm` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`L`] CL_Model_blockParamFrame_of_sat) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`nP`,`pps`,`Idss mm`] mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `r` mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
     simp[CL_Semantics_BlockBaseG_def]) >>
  mp_tac (Q.SPECL [`L`] CL_Model_hereditaryWalk) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then
    [`\r ds. CL_Semantics_ParamsOkG L k w r uf Idss Chs mm ds`,
     `nP+nIdx`, `REVERSE pps`, `pps`] mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >>
  impl_tac >-
    (rpt strip_tac >> qexists_tac `EL i pps` >>
     `oEL i pps = SOME (EL i pps)` by simp[oEL_EQ_EL] >>
     metis_tac[CL_Model_getD_reverse_of_peel]) >>
  impl_tac >-
    (mp_tac (Q.SPECL [`L`] CL_Model_piTeleAV_graded) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then
       [`nP+nIdx`, `CL_Semantics_mkPisAV pps (CL_Term_Term_sort w)`,
        `REVERSE pps`, `CL_Term_Term_sort w`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  impl_tac >- simp[CL_Semantics_ParamsOkG_def] >>
  impl_tac >- simp[CL_Semantics_ParamsOkG_def, CL_Model_WellDenotedTy_def] >>
  disch_then (qspec_then `0` mp_tac) >>
  impl_tac >- simp[] >> disch_then (qspec_then `rho` mp_tac) >>
  PURE_REWRITE_TAC [SUB_0, DROP_0] >>
  `DROP (nP+nIdx) (REVERSE pps) = []` by
    (qpat_x_assum `LENGTH pps = nP+nIdx` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[]) >>
  ASM_REWRITE_TAC [] >> simp[CL_Semantics_Sat_nil]
QED

(* Lean: ConLeche.Model.openedParams  Model_Inductives_BlockStageFormer.lean:132 *)
Theorem CL_Model_openedParams:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (cvT:CL_ConstantVal) (cvTa:CL_ConstantVal) (nP:num) (nFull:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          cvTa = cvT /\
          CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cvT F F F = CL_Except_ok () ==>
          CL_Model_FormerData L env (FST mp) cvTa nFull resSort pps ==>
          nP <= nFull ==>
          (!(tfvs:CL_Expr list) (trest:CL_Expr).
             CL_openPisAtFvars nP cvTa.type 0 = SOME (tfvs, trest) ==>
             (!(psi:CL_Name -> num).
                ?(R:CL_Term_Term).
                  CL_Model_Opened L env (FST mp) psi nP cvTa.type tfvs trest (REVERSE (TAKE nP (pps psi))) R))))
Proof
  rpt strip_tac >> qpat_x_assum `cvTa = cvT` SUBST_ALL_TAC >>
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS o REWRITE_RULE [CL_Model_FormerData_def]) >>
  drule CL_checkConstantVal_inv >> strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_opened_of) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`FST mp`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`psi`,`nP`,`cvT.type`,`tfvs`,`trest`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then
    `CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort))` mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >> strip_tac >>
  drule CL_Model_stripPisAV_of_piTeleAV >> strip_tac >>
  mp_tac CL_Model_stripPisAV_mkPisAV_take >>
  disch_then (qspecl_then [`nP`, `pps psi`, `CL_Term_Term_sort (CL_Level_eval psi resSort)`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th, optionTheory.SOME_11, pairTheory.PAIR_EQ])) >>
  qexists_tac `R` >> fs[]
QED

Theorem CL_Model_bsf_opened_checked[local]:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==>
  !env mp. CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
  !FF nP ms q nFull resSort pps.
  CL_checkBlockTele_CheckM (CL_fueledOps CL_CheckMode_verified FF) env nP ms = CL_Except_ok q ==>
  CL_Model_FormerData L env (FST mp) (FST q) nFull resSort pps ==>
  nP <= nFull ==>
  !tfvs trest. CL_openPisAtFvars nP (FST q).type 0 = SOME (tfvs,trest) ==>
  !psi. ?R. CL_Model_Opened L env (FST mp) psi nP (FST q).type tfvs trest
               (REVERSE (TAKE nP (pps psi))) R
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> PairCases_on `q` >> simp[] >> rpt strip_tac >>
  drule CL_checkBlockTele_shape >> rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_openedParams) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`FF`,`cvT`,`q0`,`nP`,`nFull`,`resSort`,`pps`] mp_tac) >>
  simp[]
QED

(* Lean: ConLeche.Model.blockParamsIff  Model_Inductives_BlockStageFormer.lean:156 *)
Theorem CL_Model_blockParamsIff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (p:CL_BlockShape) (isRec:bool) (envI:CL_Env) (p1:CL_BlockShape).
          CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p isRec =
            CL_Except_ok (envI, p1) ==>
          (!(nPOf:num -> num) (resSort:CL_Level) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
             (!(j:num). p.nP <= nPOf j) ==>
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j (CL_BlockShape_formers p) = SOME cvTa ==>
                CL_Model_FormerData L env (FST mp) cvTa (nPOf j) resSort (ppsOf j)) ==>
             (!(m1:num) (m2:num).
                m1 < LENGTH (CL_BlockShape_formers p) ==>
                m2 < LENGTH (CL_BlockShape_formers p) ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE p.nP (ppsOf m1 psi))) rho <=>
                     CL_Semantics_Sat L (REVERSE (TAKE p.nP (ppsOf m2 psi))) rho)))))
Proof
  rpt strip_tac >> drule CL_checkBlockInds_shape >> strip_tac >>
  `cvTa0 :: MAP FST cvs = CL_BlockShape_formers p` by
    metis_tac[CL_checkBlockInds_teles] >>
  qpat_x_assum `_ = CL_BlockShape_formers p` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  drule CL_checkBlockTeles_inv >> strip_tac >>
  (* Compare each member with the first member at the parameter frame. *)
  `!m. m < LENGTH (cvTa0 :: MAP FST cvs) ==> !psi rho.
       CL_Semantics_Sat L (REVERSE (TAKE p.nP (ppsOf m psi))) rho <=>
       CL_Semantics_Sat L (REVERSE (TAKE p.nP (ppsOf 0 psi))) rho` by
    (gen_tac >> Cases_on `m` >> simp[] >> rpt strip_tac >>
     rename1 `ppsOf (SUC j) psi` >>
     `j < LENGTH cvs` by metis_tac[] >>
     `j < LENGTH rest` by metis_tac[] >>
     qpat_x_assum `!i ms. oEL i rest = SOME ms ==> _`
       (qspecl_then [`j`,`EL j rest`] mp_tac) >>
     impl_tac >- simp[oEL_EQ_EL] >> strip_tac >>
     `q = EL j cvs` by fs[oEL_EQ_EL] >>
     `MEM q cvs` by metis_tac[EL_MEM] >>
     `oEL (SUC j) (cvTa0 :: MAP FST cvs) = SOME (FST q)` by
       simp[oEL_def, oEL_EQ_EL, EL_MAP] >>
     `oEL 0 (cvTa0 :: MAP FST cvs) = SOME cvTa0` by simp[oEL_def] >>
     drule CL_checkBlockAgree_inv >> disch_then drule >> strip_tac >>
     `?R0. CL_Model_Opened L env (FST mp) psi p.nP cvTa0.type tfvs0 trest0
               (REVERSE (TAKE p.nP (ppsOf 0 psi))) R0` by
       (mp_tac (Q.SPEC `L` CL_Model_bsf_opened_checked) >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- simp[] >>
        disch_then (qspecl_then [`FF`,`p.nP`,`ms0`,`(cvTa0,s0)`,`nPOf 0`,`resSort`,`ppsOf 0`] mp_tac) >>
        simp[]) >>
     `?Rq. CL_Model_Opened L env (FST mp) psi p.nP (FST q).type tfvs trest
               (REVERSE (TAKE p.nP (ppsOf (SUC j) psi))) Rq` by
       (mp_tac (Q.SPEC `L` CL_Model_bsf_opened_checked) >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- simp[] >>
        disch_then (qspecl_then [`FF`,`p.nP`,`EL j rest`,`q`,`nPOf (SUC j)`,`resSort`,`ppsOf (SUC j)`] mp_tac) >>
        simp[]) >>
     `!i. i < p.nP ==> ?a b. oEL i tfvs = SOME a /\ oEL i tfvs0 = SOME b /\
        CL_isDefEqCore CL_CheckMode_verified F env FF i (CL_Expr_fvarTypeD a)
          (CL_Expr_fvarTypeD b) = CL_Except_ok T` by
       (drule CL_checkBlockDomsAt_inv >> simp[] >> disch_tac >> rpt strip_tac >>
        first_x_assum (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
        map_every qexists_tac [`a`, `EL i tfvs0`] >> gvs[oEL_EQ_EL, EL_MAP]) >>
     `CL_Model_ClaimsAt L env (FST mp) psi FF` by metis_tac[CL_Model_claimsAt_of] >>
     mp_tac (Q.SPEC `L` CL_Model_paramFrames) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`,`psi`,`FST mp`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `FF` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`p.nP`,`0`,`cvTa0.type`,`(FST q).type`,`tfvs0`,`tfvs`, `trest0`,`trest`,
        `REVERSE (TAKE p.nP (ppsOf 0 psi))`,`REVERSE (TAKE p.nP (ppsOf (SUC j) psi))`,`R0`,`Rq`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (PURE_REWRITE_TAC [ADD_CLAUSES] >> first_assum ACCEPT_TAC) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `p.nP` mp_tac) >> impl_tac >- simp[] >>
     disch_then (qspec_then `rho` mp_tac o CONJUNCT1) >> simp[]) >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.stageBlockFormer  Model_Inductives_BlockStageFormer.lean:223 *)
Theorem CL_Model_stageBlockFormer:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvS:CL_ConstantVal) (cvTa:CL_ConstantVal) (caps:CL_IndCaps) (A:(CL_Name -> num) -> CL_Term_Term) (nP:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Env_findQ env cvS.name = NONE ==>
          ~MEM cvS.name CL_reservedBasisNames ==>
          ~CL_natOpName cvS.name ==>
          CL_Model_FormerDeclared L env (FST mp) cvS cvTa ==>
          CL_EnvWF <| consts := (CL_ConstantInfo_indInfo cvS caps :: env.consts) ; tables := env.tables |> ==>
          CL_Model_FormerData L env (FST mp) cvTa nP resSort pps ==>
          (!(psi:CL_Name -> num). CL_Term_Term_bvarsBelow 0 (A psi)) ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q cvS.levelParams ==> psi1 q = psi2 q) ==> A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho (A psi))
               (CL_Semantics_interp L rho
                  (CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort))))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L
                <| consts := (CL_ConstantInfo_indInfo cvS caps :: env.consts) ; tables := env.tables |>
                (FST mp') /\
              CL_Model_EnvModelM L
                <| consts := (CL_ConstantInfo_indInfo cvS caps :: env.consts) ; tables := env.tables |>
                (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) cvS.name A)))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_FormerDeclared _ _ _ _ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS o REWRITE_RULE [CL_Model_FormerDeclared_def]) >>
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS o REWRITE_RULE [CL_Model_FormerData_def]) >>
  `CL_Verify_ConstsBound env cvS.type` by metis_tac[CL_Verify_constsBound_of_constsResolve] >>
  `!psi. ?Ts. CL_Verify_denote (CL_Verify_acvalWith (FST mp) cvS.name A)
       <|consts := CL_ConstantInfo_indInfo cvS caps :: env.consts; tables := env.tables|>
       psi 0 cvS.type = SOME Ts /\
       (!rho. CL_Model_WellDenotedTy L rho Ts /\
          L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho Ts))` by
    (gen_tac >>
     qpat_x_assum `!psi. ?Ts Tr. _` (qspec_then `psi` strip_assume_tac) >>
     qexists_tac `Ts` >> conj_tac
     >- (mp_tac CL_Model_denote_cons_mono >>
         disch_then (qspecl_then [`env`, `FST mp`, `CL_ConstantInfo_indInfo cvS caps`, `A`] mp_tac) >>
         PURE_REWRITE_TAC [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qspecl_then [`cvS.type`,`psi`,`0`] mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qspec_then `Ts` mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
     `Tr = CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort))` by
       metis_tac[optionTheory.SOME_11] >>
     gen_tac >> qpat_x_assum `!rho. _ = _ /\ CL_Model_WellDenotedTy L rho Ts`
       (qspec_then `rho` strip_assume_tac) >> metis_tac[]) >>
  `CL_Model_ConsHead env (CL_ConstantInfo_indInfo cvS caps) A` by
    (mp_tac CL_Model_ConsHead_ofFresh >>
     disch_then (qspecl_then [`env`,`CL_ConstantInfo_indInfo cvS caps`,`A`] mp_tac) >>
     PURE_REWRITE_TAC [CL_Term_Term_Closed_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`L`] CL_Model_declStep_preserves_of_ind_member_cons) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`CL_ConstantInfo_indInfo cvS caps`, `A`] mp_tac) >>
  PURE_REWRITE_TAC [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (disj1_tac >> qexistsl_tac [`cvS`,`caps`] >> simp[]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- metis_tac[] >>
  impl_tac >- metis_tac[optionTheory.SOME_11] >>
  impl_tac >- metis_tac[optionTheory.SOME_11] >>
  simp[]
QED
