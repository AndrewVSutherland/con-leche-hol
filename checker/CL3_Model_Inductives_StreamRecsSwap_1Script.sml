Theory CL3_Model_Inductives_StreamRecsSwap_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT_SetModel_TupleTower CLT_Kernel_Env CLT_Term_Syntax
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Verify_EnvPreds CLT_Model_Env_Laws CLT_Kernel_Expr
  CLT3_Kernel_CoreDefs CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CLT_Semantics_WellDenoted CLT_Verify_ProjTele
  CLT_Kernel_Level CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_StdAxioms CLT_Verify_EnvWF
  CL_Kernel_Name_1 CLT_Verify_Level CLT_Model_Currency CLT3_Kernel_Env CL3_Verify_Extend_Recs_1
  CL3_Verify_EnvGuards_1 CL3_Verify_Extend_RecsTy_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Swap_1 CL3_Model_Swap_2 CL3_Model_Swap_3 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1
  CL3_Verify_Denote_Pinned_1 CL3_Semantics_DivModEval_1 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val swapTyP_lfp1 = rpt gen_tac >> strip_tac >>
  first_assum (mp_tac o MATCH_MP CL_Model_EnvModelM_lfp_ok_transport) >>
  disch_then (qspecl_then [`env0`,`(mp0,mp1)`] mp_tac);
val swapTyP_opstac =
  `IS_SOME (CL_Env_findQ env0 c)` by metis_tac[optionTheory.IS_SOME_DEF] >>
  fs[optionTheory.IS_SOME_EXISTS] >> first_x_assum drule_all >> disch_then (qspec_then `phi` strip_assume_tac) >> rpt conj_tac
  >> FIRST [(irule CL_Verify_natOpDepsOk_of_find >> qexists_tac `env0` >> rw[] >>
      qpat_assum `!n ci. CL_reservedRecName n /\ _ ==> _` irule >> fs[CL_reservedRecName_def] >> metis_tac[CL_natOpDeps_mem]), metis_tac[]];
val swapTyP_tblpre = `CL_Env_findTableQ env0 TT = SOME tbl` by metis_tac[CL_SwapCongr_tableEq] >>
  qpat_x_assum `!phi. CL_Model_TowerOk _ _ _ _` (qspec_then `phi` mp_tac) >> rw[CL_Model_TowerOk_def] >>
  first_x_assum drule >> rw[CL_Model_TowerTableLaw_def, CL_Model_TowerEtaLaw_def] >>
  `CL_Env_findQ env3 TT = SOME (CL_ConstantInfo_indInfo cvT capsT)` by
     (qpat_assum `!n ci. CL_Env_findQ env0 n = SOME ci ==> _ ==> CL_Env_findQ env3 n = SOME ci` irule >> fs[]) >>
  gvs[] >>
  `CL_Env_findQ env0 TT = SOME (CL_ConstantInfo_indInfo cvT capsT)` by (qpat_assum `!n ci. CL_Env_findQ env3 n = SOME ci ==> _ ==> _` (drule_then irule) >> simp[])
  >- (first_x_assum (drule_then (drule_then strip_assume_tac)) >> metis_tac[]);
val swapTyP_tbltac = swapTyP_tblpre >> first_x_assum (drule_then (drule_then (fn th => assume_tac (CONJUNCT2 th)))) >>
  pop_assum (fn th => first_assum (assume_tac o MATCH_MP th)) >>
  irule CL_Model_EtaCoherent_transport >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`env0`, `(\x ts x1. ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x1) (COUNT_LIST (tbl:CL_ProjTable).numFields))`, `mp0`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC) >> rpt strip_tac >> TRY (fs[] >> NO_TAC) >>
  qpat_assum `!n ci. CL_Env_findQ env3 n = SOME ci ==> _ ==> _` (drule_then irule) >> simp[];
val swapTyP_enttac = `CL_Env_findProjQ env0 TT i = SOME entry` by metis_tac[CL_SwapCongr_projEq] >>
  qpat_x_assum `!phi. CL_Model_TowerOk _ _ _ _` (qspec_then `phi` mp_tac) >> rw[CL_Model_TowerOk_def] >>
  first_x_assum drule >> rw[CL_Model_TowerEntryLaw_def] >>
  `CL_Env_findQ env3 entry.structName = SOME (CL_ConstantInfo_indInfo cvT capsT)` by
     (qpat_assum `!n ci. CL_Env_findQ env0 n = SOME ci ==> _ ==> CL_Env_findQ env3 n = SOME ci` irule >> fs[])
  >- metis_tac[]
  >> qexistsl_tac [`cvC`,`iT`] >> conj_tac
  >- (qpat_assum `!n ci. CL_Env_findQ env0 n = SOME ci ==> _ ==> CL_Env_findQ env3 n = SOME ci` irule >> fs[])
  >> conj_tac >- fs[] >> rpt gen_tac >> strip_tac >>
  `CL_Model_TowerGuardAt L env3 mp0 phi entry us cvC ==> CL_Model_TowerGuardAt L env0 mp0 phi entry us cvC` by (
     strip_tac >> irule CL_Model_TowerGuardAt_mono >> rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`env3`,`mp0`] >> fs[]) >>
  first_x_assum (drule_then strip_assume_tac) >> conj_tac
  >- (qexists_tac `Ta` >> conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> rpt (disch_then assume_tac) >>
      qpat_x_assum `!rho vs x rest. _` irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >> qexists_tac `TCa` >> conj_tac >- first_assum ACCEPT_TAC >> metis_tac[];

(* Lean: ConLeche.Model.EnvModelM.swapTyP  Model_Inductives_StreamRecsSwap.lean:39 *)
Theorem CL_Model_EnvModelM_swapTyP:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env0:CL_Env) (env3:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env0 (FST mp) /\ CL_Model_EnvModelM L env0 (FST mp) (SND mp) ==>
       CL_SwapTyList env0.consts env3.consts ==>
       env3.tables = env0.tables ==>
       CL_EnvWF env3 ==>
       CL_RecCtorsStored env3 ==>
       CL_Verify_BasisPinnedTT env3 (FST mp) ==>
       CL_ProjOkT env3 ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env3 m3 ==>
          m3 = FST mp ==>
          (!(phi:CL_Name -> num). CL_Model_RecRules L env3 m3 phi)) ==>
       (!(c:CL_ConstantInfo).
          MEM c env3.consts ==>
          ~MEM c env0.consts ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (FST mp) env3 psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta) /\
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env3 psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) /\
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env3 psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (FST mp (CL_ConstantInfo_name c) psi))
                  (CL_Semantics_interp L rho ta)))) ==>
       (?(mp3:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env3 (FST mp3) /\ CL_Model_EnvModelM L env3 (FST mp3) (SND mp3)) /\
          FST mp3 = FST mp /\
          FST mp3 = FST mp))
Proof
  rpt strip_tac >> PairCases_on `mp` >> gvs[] >>
  qexists_tac `(mp0, mp1)` >> simp[] >>
  `CL_SwapCongr env0 env3` by metis_tac[CL_SwapTyList_congrEnv] >>
  `!psi d e. CL_Verify_denote mp0 env0 psi d e = CL_Verify_denote mp0 env3 psi d e`
     by metis_tac[CL_Model_denote_swap] >>
  drule CL_swapTy_findQ_corrEnv >> strip_tac >>
  `(!n ci. CL_Env_findQ env3 n = SOME ci ==> (!cv mI rP isK rules. ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==> CL_Env_findQ env0 n = SOME ci) /\
   (!n ci. CL_Env_findQ env0 n = SOME ci ==> (!cv mI rP isK rules. ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==> CL_Env_findQ env3 n = SOME ci) /\
   (!n. IS_SOME (CL_Env_findQ env0 n) <=> IS_SOME (CL_Env_findQ env3 n)) /\
   (CL_natLitSupported env0 <=> CL_natLitSupported env3) /\
   (!c. CL_natOpGuard env0 c <=> CL_natOpGuard env3 c)` by fs[CL_SwapCongr_def] >>
  `CL_Model_EnvModel L env3 mp0` by (
     fs[CL_Model_EnvModel_def] >> rpt strip_tac >>
     qpat_x_assum `!n. CL_Env_findQ env3 n = _ \/ _` (qspec_then `n` strip_assume_tac) >> gvs[] >>
     qpat_x_assum `!n ci. CL_Env_findQ env0 n = SOME ci ==> !psi1 psi2. _` (drule_then irule) >>
     gvs[CL_ConstantInfo_toConstantVal_def]) >>
  `!n ci. CL_reservedRecName n /\ CL_Env_findQ env0 n = SOME ci ==>
      ?ci'. CL_Env_findQ env3 n = SOME ci' /\ CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci` by (
     rpt strip_tac >>
     qpat_x_assum `!n. CL_Env_findQ env3 n = _ \/ _` (qspec_then `n` strip_assume_tac) >> gvs[]) >>
  sg `!D. MEM D mp1 ==> CL_Model_LfpClause L mp0 D /\ CL_Model_LfpStored L env3 D /\ CL_Model_LfpReads L mp0 env3 D /\ CL_Model_LfpCtorReads L mp0 env3 D /\ CL_Model_LfpCaps L env3 D`
  >- (swapTyP_lfp1 >> impl_tac >- fs[] >> disch_then (qspecl_then [`env3`,`mp0`] mp_tac) >>
      impl_tac >- metis_tac[] >> impl_tac >- simp[] >> impl_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
      disch_then (qspec_then `D` mp_tac) >> fs[]) >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >> simp[CL_Model_EnvModelM_def] >> strip_tac >>
  qpat_x_assum `!psi d e. CL_Verify_denote mp0 env0 psi d e = _` (fn th => fs[GSYM th] >> assume_tac th) >>
  rpt conj_tac
  >- (rpt strip_tac >> Cases_on `MEM c env0.consts` >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `MEM c env0.consts` >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `MEM c env0.consts` >> metis_tac[])
  >- (fs[CL_Model_AcvalDefnInst_def] >> rpt strip_tac >> drule_all CL_swapTy_mem_corr >> strip_tac >>
      gvs[CL_SwapPairTy_def] >> first_x_assum irule >> metis_tac[])
  >- gvs[CL_Model_NatHeads_def]
  >- (rw[CL_Model_NatOps_def] >> fs[CL_Model_NatOps_def] >> swapTyP_opstac)
  >- (rw[CL_Model_DivMod_def] >> fs[CL_Model_DivMod_def] >> swapTyP_opstac)
  >- (rw[CL_Model_EqLaw_def] >>
      `CL_Verify_PinCopy ci (CL_pinnedInfo CL_eqName)` by (fs[CL_Verify_BasisPinnedTT_def] >> first_x_assum drule >> simp[CL_reservedBasisNames_def]) >>
      drule CL_Verify_eqCopy_not_rec >> strip_tac >>
      `CL_Env_findQ env0 CL_eqName = SOME ci` by metis_tac[] >>
      fs[CL_Model_EqLaw_def] >> first_x_assum drule_all >> simp[])
  >- (rw[CL_Model_ReduceOps_def] >>
      `CL_Env_findQ env0 c = SOME (CL_ConstantInfo_axiomInfo cv)` by (qpat_assum `!n ci. CL_Env_findQ env3 n = SOME ci ==> _ ==> _` (drule_then irule) >> simp[]) >>
      fs[CL_Model_ReduceOps_def] >> first_x_assum drule_all >> disch_then strip_assume_tac >> fs[] >> metis_tac[])
  >> rw[CL_Model_TowerOk_def]
  >- swapTyP_tbltac
  >> swapTyP_enttac
QED
