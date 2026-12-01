Theory Frag_BlockModel_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1 Frag_BlockModel_2
  Frag_BlockModel_3

(* Lean: Fragment.install_ind'  BlockModel.lean:567 *)
Theorem install_ind':
  IndLib L /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  !M. BlockModel L env M ==> IndSpec_Ok lo SS env ==>
    ?M'. BlockModel L (IndSpec_install SS env) M' /\
      (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
      M' = IndSpec_M3 L SS M
Proof
  rpt strip_tac >>
  fs[BlockModel_def] >>
  ‘IndLib L /\ LevelOracle lo’ by simp[] >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  ‘IndSpec_Scoped SS env’ by metis_tac[IndSpec_Ok_scoped] >>
  ‘IndSpec_ContScoped SS env’ by metis_tac[IndSpec_contScoped_of_plain] >>
  ‘IndSpec_NoCont SS’ by metis_tac[IndSpec_noCont_of_plain] >>
  ‘AgreeOn env M (IndSpec_M3 L SS M)’ by metis_tac[IndSpec_agree_M3] >>
  ‘!ls. IndSpec_Agree SS env M (IndSpec_M3 L SS M) ls ls’ by
    simp[IndSpec_Agree_def] >>
  ‘!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
       MAP (\(c : CtorSpec). c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE’ by
    metis_tac[IndSpec_Ok_fresh] >>
  ‘!n. IS_SOME (Env_findQ env n) ==>
       IS_SOME (Env_findQ (IndSpec_install SS env) n)’ by
    (gen_tac >> Cases_on ‘Env_findQ env n’ >> simp[] >>
     metis_tac[IndSpec_findQ_mono_install, IS_SOME_DEF]) >>
  ‘IndSpec_Scoped SS (IndSpec_install SS env)’ by metis_tac[IndSpec_Scoped_mono] >>
  ‘ALL_DISTINCT (MAP (\(c : CtorSpec). c.name) SS.toIndBase.ctors)’ by
    metis_tac[IndSpec_Ok_nodup_ctors] >>
  ‘SS.toIndBase.name <> SS.toIndBase.recName’ by metis_tac[IndSpec_Ok_name_ne_rec] >>
  ‘SS.toIndBase.recName <> SS.toIndBase.name’ by metis_tac[] >>
  ‘IndSpec_ctorOfQ SS SS.toIndBase.name = NONE’ by metis_tac[IndSpec_Ok_ctorOfQ_name] >>
  ‘IndSpec_ctorOfQ SS SS.toIndBase.recName = NONE’ by metis_tac[IndSpec_Ok_ctorOfQ_rec] >>
  ‘!c. MEM c SS.toIndBase.ctors ==> Env_findQ (IndSpec_envInd SS env) c.name = NONE’ by
    (rpt strip_tac >>
     ‘MEM c.name (MAP (\(c : CtorSpec). c.name) SS.toIndBase.ctors)’ by
       (simp[MEM_MAP] >> qexists_tac ‘c’ >> simp[]) >>
     ‘c.name <> SS.toIndBase.name’ by
       (‘~MEM SS.toIndBase.name (SS.toIndBase.recName :: MAP (\(c : CtorSpec). c.name) SS.toIndBase.ctors)’ by
          metis_tac[IndSpec_Ok_name_not_mem] >> strip_tac >> fs[]) >>
     simp[IndSpec_envInd_findQ] >>
     qpat_x_assum ‘!m. MEM m _ ==> Env_findQ env m = NONE’ (qspec_then ‘c.name’ mp_tac) >> simp[]) >>
  ‘Env_findQ (IndSpec_envCtors SS env) SS.toIndBase.recName = NONE’ by
    (simp[IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >>
     qpat_x_assum ‘!m. MEM m _ ==> Env_findQ env m = NONE’
       (qspec_then ‘SS.toIndBase.recName’ mp_tac) >> simp[]) >>
  ‘!ls ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
           IndSpec_DomsBounded L SS M ls ps’ by
    (rpt strip_tac >>
     qabbrev_tac ‘ls' = MAP (IndSpec_psi SS ls) SS.toIndBase.lparams’ >>
     ‘IndSpec_psi SS ls' = IndSpec_psi SS ls’ by
       simp[Abbr ‘ls'’, IndSpec_psi_def, valOf_map_valOf] >>
     ‘IndSpec_Agree SS env M M ls' ls’ by simp[IndSpec_Agree_def, AgreeOn_def] >>
     ‘LENGTH ps = IndSpec_nP SS’ by metis_tac[FitsVals_length, IndSpec_nP_def] >>
     ‘IndSpec_DomsBounded L SS M ls' ps’ by
       (qunabbrev_tac ‘ls'’ >>
        irule IndSpec_domsBounded_of >> simp[] >>
        qexistsl_tac [‘env’, ‘lo’] >> simp[]) >>
     metis_tac[IndSpec_Agree_domsBounded_imp]) >>
  ‘IndSpec_Reader2 L env SS M (\n. 0) (IndSpec_M3 L SS M) (\n. 0)’ by
    metis_tac[IndSpec_reader3] >>
  conj_tac >- (
    simp[BlockModel_def] >>
    conj_tac >- metis_tac[IndSpec_mInstall] >>
    rpt gen_tac >> disch_tac >> disch_tac >>
    qpat_x_assum ‘Env_findQ (IndSpec_install SS env) KK = SOME ci’ mp_tac >>
    simp[IndSpec_install_findQ, IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >>
    Cases_on ‘KK = SS.toIndBase.recName’ >> simp[] >- (strip_tac >> gvs[IndSpec_recInfo_def]) >>
    Cases_on ‘IndSpec_ctorOfQ SS KK’ >> simp[] >- (
      Cases_on ‘KK = SS.toIndBase.name’ >> simp[] >- (
        strip_tac >> gvs[IndSpec_indInfo_def] >>
        simp[IndSpec_BlockLaw_def] >>
        rpt conj_tac
        >- simp[IndSpec_install_findQ, IndSpec_envCtors_findQ, IndSpec_envInd_findQ]
        >- (rpt strip_tac >>
            ‘c.name <> SS.toIndBase.recName’ by metis_tac[IndSpec_Ok_ctor_ne_rec] >>
            ‘IndSpec_ctorOfQ SS c.name = SOME (j,c)’ by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
            simp[IndSpec_install_findQ, IndSpec_envCtors_findQ])
        >- (gen_tac >> fs[IndSpec_Reader2_def, IndSpec_Reader_def] >>
            metis_tac[IndSpec_famSet_eq_famSetF, IndSpec_Agree_famSet_eq])
        >- (rpt strip_tac >> fs[IndSpec_Reader2_def] >>
            ‘MEM c SS.toIndBase.ctors’ by (fs[oEL_EQ_EL] >> simp[MEM_EL] >> qexists_tac ‘j’ >> simp[]) >>
            metis_tac[IndSpec_Agree_ctorSet_eq])
        >- (rpt strip_tac >>
            ‘FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps’ by
              metis_tac[IndSpec_Agree_fitsParams_iff] >>
            metis_tac[IndSpec_Agree_domsBounded_imp])) >>
      strip_tac >>
      ‘IndSpec_BlockLaw L spec env M’ by metis_tac[] >>
      ‘IndSpec_BlockLaw L spec env (IndSpec_M3 L SS M)’ by metis_tac[IndSpec_BlockLaw_transport] >>
      ‘IndSpec_BlockLaw L spec (IndSpec_envInd SS env) (IndSpec_M3 L SS M)’ by
        metis_tac[IndSpec_envInd_def, IndSpec_BlockLaw_add, IndSpec_Ok_freshI] >>
      ‘IndSpec_BlockLaw L spec (IndSpec_envCtors SS env) (IndSpec_M3 L SS M)’ by
        (simp[IndSpec_envCtors_def] >> irule IndSpec_BlockLaw_foldl >> simp[]) >>
      simp[IndSpec_install_def] >> metis_tac[IndSpec_BlockLaw_add]) >>
    PairCases_on ‘x’ >> simp[] >> strip_tac >> gvs[IndSpec_ctorInfo_def]) >>
  fs[AgreeOn_def]
QED
