Theory CL3_Model_Swap_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_SetTheory_Core CLT_Verify_Denote_Pinned CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_TrustAxioms CLT_SetModel_TupleTower
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Kernel_Basis_Names
  CLT_Semantics_WellDenoted CLT_Verify_ProjTele CLT_Kernel_Level CLT3_Kernel_CoreDefs CLT3_Kernel_StdAxioms
  CLT_Verify_Level CLT_Model_Currency CL3_Verify_Extend_Recs_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_EnvGuards_1
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Verify_Denote_Pinned_1
  CL3_Semantics_DivModEval_1 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2 CL3_Model_Swap_1
  CL3_Model_Swap_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem swap_lookup_value:
  !e0 e3. CL_SwapShList e0.consts e3.consts ==>
    ((!n ci. CL_Env_findQ e0 n = SOME ci ==>
       ?cj. CL_Env_findQ e3 n = SOME cj /\
            CL_ConstantInfo_toConstantVal cj = CL_ConstantInfo_toConstantVal ci) /\
     (!n ci. CL_Env_findQ e3 n = SOME ci ==>
       ?cj. CL_Env_findQ e0 n = SOME cj /\
            CL_ConstantInfo_toConstantVal cj = CL_ConstantInfo_toConstantVal ci))
Proof
  rpt gen_tac >> disch_tac >> drule CL_swapSh_findQ_corrEnv >> disch_tac >>
  conj_tac >> rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `n` strip_assume_tac) >>
  gvs [CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

Theorem swap_member_value:
  !e0 e3. CL_SwapShList e0.consts e3.consts ==>
    !ci. MEM ci e3.consts ==>
      ?cj. MEM cj e0.consts /\
           CL_ConstantInfo_toConstantVal cj = CL_ConstantInfo_toConstantVal ci /\
           CL_ConstantInfo_name cj = CL_ConstantInfo_name ci
Proof
  rpt gen_tac >> disch_tac >> drule CL_swapSh_mem_corr >>
  simp [CL_SwapPairSh_def, CL_ConstantInfo_name_def] >>
  metis_tac [CL_ConstantInfo_toConstantVal_def]
QED

Theorem swap_member_defn:
  !e0 e3. CL_SwapShList e0.consts e3.consts ==>
    !cv v h. MEM (CL_ConstantInfo_defnInfo cv v h) e3.consts ==>
      MEM (CL_ConstantInfo_defnInfo cv v h) e0.consts
Proof
  rpt gen_tac >> disch_tac >> drule CL_swapSh_mem_corr >>
  simp [CL_SwapPairSh_def] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> gvs []
QED

Theorem swap_lookup_nonrec:
  !e0 e3. CL_SwapCongr e0 e3 ==>
     (!n cv caps. CL_Env_findQ e3 n = SOME (CL_ConstantInfo_indInfo cv caps) <=>
                  CL_Env_findQ e0 n = SOME (CL_ConstantInfo_indInfo cv caps)) /\
     (!n cv np nf it. CL_Env_findQ e3 n = SOME (CL_ConstantInfo_ctorInfo cv np nf it) <=>
                     CL_Env_findQ e0 n = SOME (CL_ConstantInfo_ctorInfo cv np nf it)) /\
     (!n cv. CL_Env_findQ e3 n = SOME (CL_ConstantInfo_axiomInfo cv) <=>
             CL_Env_findQ e0 n = SOME (CL_ConstantInfo_axiomInfo cv))
Proof
  rw [CL_SwapCongr_def] >> eq_tac >> strip_tac >>
  first_x_assum irule >> simp []
QED

Theorem swap_tower:
  !e0 e3. CL_SwapCongr e0 e3 ==>
    !L m phi. CL_Model_TowerOk L e3 m phi <=> CL_Model_TowerOk L e0 m phi
Proof
  rpt gen_tac >> disch_tac >>
  drule_then strip_assume_tac swap_lookup_nonrec >>
  drule_then assume_tac CL_SwapCongr_tableEq >>
  drule_then assume_tac CL_SwapCongr_projEq >>
  `!m phi d e. CL_Verify_denote m e3 phi d e = CL_Verify_denote m e0 phi d e` by
    metis_tac [CL_Model_denote_swap] >>
  rpt gen_tac >>
  asm_simp_tac std_ss [CL_Model_TowerOk_def, CL_Model_TowerTableLaw_def,
    CL_Model_TowerEtaLaw_def, CL_Model_EtaCoherent_def, CL_Model_TowerEntryLaw_def,
    CL_Model_TowerGuardAt_def, CL_Model_RowsAt_def]
QED

(* Lean: ConLeche.Model.EnvModelM.swapP  Model_Swap.lean:154 *)
Theorem CL_Model_EnvModelM_swapP:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env0:CL_Env) (env3:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env0 (FST mp) /\ CL_Model_EnvModelM L env0 (FST mp) (SND mp) ==>
       CL_SwapShList env0.consts env3.consts ==>
       env3.tables = env0.tables ==>
       CL_EnvWF env3 ==>
       CL_RecCtorsStored env3 ==>
       CL_Verify_BasisPinnedTT env3 (FST mp) ==>
       CL_ProjOkT env3 ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env3 m3 ==>
          m3 = FST mp ==>
          (!(phi:CL_Name -> num). CL_Model_RecRules L env3 m3 phi)) ==>
       (?(mp3:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env3 (FST mp3) /\ CL_Model_EnvModelM L env3 (FST mp3) (SND mp3)) /\
          FST mp3 = FST mp /\
          FST mp3 = FST mp))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `CL_Model_EnvModel L env0 (FST mp) /\ CL_Model_EnvModelM L env0 (FST mp) (SND mp)` by simp [] >>
  `CL_SwapCongr env0 env3` by metis_tac [CL_SwapShList_congrEnv] >>
  drule_then strip_assume_tac swap_lookup_value >>
  `!psi d e. CL_Verify_denote (FST mp) env3 psi d e = CL_Verify_denote (FST mp) env0 psi d e` by
    metis_tac [CL_Model_denote_swap] >>
  `CL_Model_EnvModel L env3 (FST mp)` by
    (qpat_x_assum `CL_Model_EnvModel L env0 _ /\ _`
      (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModel_def]) >>
     simp [CL_Model_EnvModel_def] >> metis_tac []) >>
  qexists_tac `mp` >> simp [] >>
  `!D. MEM D (SND mp) ==>
       CL_Model_LfpClause L (FST mp) D /\
       CL_Model_LfpStored L env3 D /\
       CL_Model_LfpReads L (FST mp) env3 D /\
       CL_Model_LfpCtorReads L (FST mp) env3 D /\
       CL_Model_LfpCaps L env3 D` by
    (drule_then (qspecl_then [`env0`,`mp`] mp_tac) CL_Model_EnvModelM_lfp_ok_transport >>
     disch_then (drule_then (qspecl_then [`env3`,`FST mp`] mp_tac)) >>
     simp [] >> fs [CL_SwapCongr_def]) >>
  drule_then assume_tac swap_member_value >>
  drule_then assume_tac swap_member_defn >>
  drule_then strip_assume_tac swap_lookup_nonrec >>
  `!c. EVERY (CL_natOpPinnedOk env0) (CL_natOpDeps c) ==>
       EVERY (CL_natOpPinnedOk env3) (CL_natOpDeps c)` by
    (gen_tac >> mp_tac (Q.SPECL [`env0`,`env3`,`c`] CL_Verify_natOpDepsOk_of_find) >>
     impl_tac >- simp [] >> impl_tac >- simp [] >> simp []) >>
  `!ci. CL_Env_findQ env3 CL_eqName = SOME ci ==> CL_Env_findQ env0 CL_eqName = SOME ci` by
    (rpt strip_tac >>
     `MEM CL_eqName CL_reservedBasisNames` by simp [CL_reservedBasisNames_def] >>
     fs [CL_Verify_BasisPinnedTT_def, CL_SwapCongr_def] >>
     metis_tac [CL_Verify_eqCopy_not_rec]) >>
  `!phi. CL_Model_RecRules L env3 (FST mp) phi` by
    (qpat_x_assum `!m3. CL_Model_EnvModel L env3 m3 ==> _`
       (qspec_then `FST mp` mp_tac) >> simp []) >>
  `!phi. CL_Model_TowerOk L env0 (FST mp) phi ==> CL_Model_TowerOk L env3 (FST mp) phi` by
    (drule_then (qspecl_then [`L`,`FST mp`] mp_tac) swap_tower >> simp []) >>
  qpat_x_assum `CL_SwapCongr env0 env3` (strip_assume_tac o REWRITE_RULE [CL_SwapCongr_def]) >>
  qpat_x_assum `CL_Model_EnvModel L env0 _ /\ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  simp [CL_Model_EnvModelM_def] >>
  rpt conj_tac
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (fs [CL_Model_AcvalDefnInst_def] >> metis_tac [])
  >- (fs [CL_Model_NatHeads_def] >> metis_tac [])
  >- (simp [CL_Model_NatOps_def] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `!n ci. CL_Env_findQ env3 n = SOME ci ==> ?cj. _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `!phi. CL_Model_NatOps L env0 (FST mp) phi`
        (drule_then (drule_then (qspec_then `phi` strip_assume_tac)) o
         PURE_REWRITE_RULE [CL_Model_NatOps_def]) >>
      conj_tac
      >- (qpat_assum `!n. CL_natOpGuard env0 n <=> CL_natOpGuard env3 n`
            (qspec_then `c` mp_tac) >> simp [])
      >- simp [])
  >- (simp [CL_Model_DivMod_def] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `!n ci. CL_Env_findQ env3 n = SOME ci ==> ?cj. _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `!phi. CL_Model_DivMod L env0 (FST mp) phi`
        (drule_then (drule_then (qspec_then `phi` strip_assume_tac)) o
         PURE_REWRITE_RULE [CL_Model_DivMod_def]) >>
      conj_tac
      >- (qpat_assum `!n. CL_natOpGuard env0 n <=> CL_natOpGuard env3 n`
            (qspec_then `c` mp_tac) >> simp [])
      >- simp [])
  >- (simp [CL_Model_EqLaw_def] >> rpt gen_tac >> disch_tac >>
      qpat_assum `!ci. CL_Env_findQ env3 CL_eqName = SOME ci ==> _`
        (drule_then assume_tac) >>
      qpat_x_assum `CL_Model_EqLaw L env0 (FST mp)`
        (mp_tac o Q.SPECL [`ci`,`p`] o PURE_REWRITE_RULE [CL_Model_EqLaw_def]) >> simp [])
  >- (qpat_x_assum `CL_Model_ReduceOps L env0 (FST mp)` mp_tac >>
      asm_simp_tac std_ss [CL_Model_ReduceOps_def])
QED
