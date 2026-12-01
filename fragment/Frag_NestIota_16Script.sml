Theory Frag_NestIota_16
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
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15

Theorem ctor_appK_model_type:
  SetLib L ==> EnvModel L env A ==>
  Env_findQ env c.name = SOME (IndSpec_ctorInfo KS c) ==>
  LENGTH usj = LENGTH KS.toIndBase.lparams ==>
  WellDenoted L A (Level_substVal phi KS.toIndBase.lparams usj) rho
    (IndSpec_ctorType KS c) /\
  SetLib_IsTy L (interp L A (Level_substVal phi KS.toIndBase.lparams usj) rho
    (IndSpec_ctorType KS c))
Proof
  strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EnvModel _ _ _` (strip_assume_tac o REWRITE_RULE [EnvModel_def]) >>
  qpat_x_assum `!c ci. Env_findQ env c = SOME ci ==> !phi rho ls. _`
    (qspecl_then [`c.name`, `IndSpec_ctorInfo KS c`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`phi`, `rho`, `usj`] mp_tac) >>
  simp[IndSpec_ctorInfo_def, WellDenoted_instL, interp_instL]
QED

(* Lean: Fragment.IndSpec.ctor_appK  NestIota.lean:2493 *)
Theorem IndSpec_ctor_appK:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho usj. (LENGTH usj = LENGTH (NestInfo_KS N).toIndBase.lparams) ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> !ps2 fs. (LENGTH ps2 = NestInfo_nPK N) ==> (LENGTH fs = LENGTH
    c.fields) ==> TeleFitV L (IndSpec_M3N L SS M N) (Level_substVal phi (NestInfo_KS N).toIndBase.lparams usj)
    rho (IndSpec_ctorType (NestInfo_KS N) c) (REVERSE ps2 ++ REVERSE fs) ==> (appList L (IndSpec_M3N L SS M N
    c.name (MAP (Level_eval phi) usj)) (REVERSE ps2 ++ REVERSE fs) = IndSpec_ctorVal L (NestInfo_KS N) (MAP
    (Level_substVal phi (NestInfo_KS N).toIndBase.lparams usj) (NestInfo_KS N).toIndBase.lparams) j fs)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  drule_all IndSpec_K_law >> strip_tac >>
  `EnvModel L env (IndSpec_M3N L SS M N)` by
    (irule IndSpec_m3N >> simp[] >> qexists_tac `lo` >> simp[]) >>
  `AgreeOn env M (IndSpec_M3N L SS M N)` by (irule IndSpec_agree_M3N >> simp[] >> qexists_tac `lo` >> simp[]) >>
  qabbrev_tac `KS = NestInfo_KS N` >>
  `KS.toIndBase = N.K /\ KS.nest = NONE` by simp[Abbr`KS`, NestInfo_KS_def, IndBase_spec_def] >>
  `MEM c KS.toIndBase.ctors` by (fs[oEL_EQ_EL, MEM_EL] >> metis_tac[]) >>
  `LENGTH ps2 = IndSpec_nP KS` by fs[IndSpec_nP_def, NestInfo_nPK_def] >>
  `Env_findQ env c.name = SOME (IndSpec_ctorInfo KS c)` by
    (qpat_x_assum `!j c. _ ==> Env_findQ env c.name = _`
      (qspecl_then [`j`, `c`] mp_tac) >> simp[]) >>
  `IS_SOME (Env_findQ env N.K.name) /\ IS_SOME (Env_findQ env c.name)` by
    simp[] >>
  `!ls. M KS.toIndBase.name ls = IndSpec_famSetF L KS M ls (IndSpec_Fam L KS M)` by
    fs[IndSpec_famSet_def] >>
  `IndSpec_M1 L KS M = M` by
    (simp[FUN_EQ_THM, IndSpec_M1_def, IndSpec_M1F_def] >> rpt gen_tac >> IF_CASES_TAC >> fs[IndSpec_famSet_def]) >>
  `IndSpec_NoRecDep KS /\ ALL_DISTINCT KS.toIndBase.lparams /\
   (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped KS env (LENGTH c.fields - 1 - i) f)` by
    (qpat_x_assum `IndSpec_Scoped KS env` mp_tac >>
     simp[IndSpec_Scoped_def, IndSpec_NoRecDep_def] >> metis_tac[]) >>
  `WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi KS.toIndBase.lparams usj) rho
     (IndSpec_ctorType KS c) /\
   SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi KS.toIndBase.lparams usj) rho
     (IndSpec_ctorType KS c))` by
    (drule_all ctor_appK_model_type >> disch_then (qspecl_then [`rho`, `phi`] ACCEPT_TAC)) >>
  qabbrev_tac `theta = Level_substVal phi KS.toIndBase.lparams usj` >>
  `!phi'. (!n. MEM n KS.toIndBase.lparams ==> phi' n = theta n) ==>
    !A. AgreeOn env M A /\
    (!ls. A KS.toIndBase.name ls = IndSpec_famSetF L KS M ls (IndSpec_Fam L KS M)) ==>
    IndSpec_Reader L KS env M theta (IndSpec_Fam L KS M) A phi'` by
    (rw[IndSpec_Reader_def] >> irule IndSpec_adm_Fam_of >> simp[] >>
     irule IndSpec_contOk_of_plain >> simp[]) >>
  `IndSpec_Reader L KS env M theta (IndSpec_Fam L KS M) (IndSpec_M3N L SS M N) theta` by
    (first_x_assum irule >> simp[] >> fs[AgreeOn_def] >> metis_tac[]) >>
  `IndSpec_NestFit L KS M theta` by (irule IndSpec_NestFit_of_plain >> simp[]) >>
  `LENGTH (REVERSE ps2 ++ REVERSE fs) = LENGTH (IndSpec_fieldCtx KS c.fields ++ KS.toIndBase.params)` by
    (fs[IndSpec_length_fieldCtx, IndSpec_nP_def, NestInfo_nPK_def] >> decide_tac) >>
  `FitsVals L (IndSpec_M3N L SS M N) theta rho (IndSpec_fieldCtx KS c.fields ++ KS.toIndBase.params)
     (fs ++ ps2)` by
    (qpat_x_assum `TeleFitV _ _ _ _ _ _` mp_tac >>
     simp[IndSpec_ctorType_def, TeleFitV_mkPis, REVERSE_APPEND]) >>
  `LENGTH fs = LENGTH (IndSpec_fieldCtx KS c.fields)` by simp[IndSpec_length_fieldCtx] >>
  `FitsVals L (IndSpec_M3N L SS M N) theta rho KS.toIndBase.params ps2 /\
   FitsVals L (IndSpec_M3N L SS M N) theta (consList ps2 rho) (IndSpec_fieldCtx KS c.fields) fs` by
    (qpat_x_assum `FitsVals _ _ _ _ (_ ++ _) _` mp_tac >> simp[FitsVals_append]) >>
  `FitsVals L M (IndSpec_psi KS (MAP theta KS.toIndBase.lparams)) (base L) KS.toIndBase.params ps2` by
    (drule_all IndSpec_Reader_fits_params >>
     disch_then (qspecl_then [`rho`, `ps2`] mp_tac) >> simp[]) >>
  drule_all IndSpec_Reader_idxFit_of_wd >> strip_tac >>
  `IndSpec_FitsFields L KS M (MAP theta KS.toIndBase.lparams) (IndSpec_Fam L KS M (MAP theta KS.toIndBase.lparams) ps2) ps2 c.fields fs` by
    (drule_all IndSpec_Reader_fits_fieldCtx >>
     disch_then (qspec_then `fs` mp_tac) >> simp[]) >>
  `!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
    IndSpec_IdxFitAt L KS M theta ps2 (IndSpec_earlier fs k) f` by
    (qpat_x_assum `!fs. IndSpec_FitsFields _ _ _ _ _ _ _ fs ==> _` (qspec_then `fs` mp_tac) >>
     simp[]) >>
  `IndSpec_Reader L KS env M theta (IndSpec_Fam L KS M) (IndSpec_M1 L KS M) (IndSpec_psi KS (MAP theta KS.toIndBase.lparams))` by
    (first_x_assum irule >> conj_tac
     >- (rw[] >> metis_tac[IndSpec_psi_map_agree]) >>
     fs[AgreeOn_def, IndSpec_famSet_def]) >>
  `FitsVals L (IndSpec_M1 L KS M) (IndSpec_psi KS (MAP theta KS.toIndBase.lparams)) (consList ps2 (base L))
       (IndSpec_fieldCtx KS c.fields) fs` by
    (drule_all IndSpec_Reader_fits_fieldCtx_of_idx >>
     disch_then (qspec_then `base L` ACCEPT_TAC)) >>
  `FitsVals L (IndSpec_M1 L KS M) (IndSpec_psi KS (MAP theta KS.toIndBase.lparams)) (base L)
      (IndSpec_fieldCtx KS c.fields ++ KS.toIndBase.params) (fs ++ ps2)` by
    (fs[FitsVals_append] >> metis_tac[]) >>
  `(MAP theta KS.toIndBase.lparams) = MAP (Level_eval phi) usj` by fs[Abbr`theta`, map_substVal_eq] >>
  `IndSpec_M3N L SS M N c.name (MAP theta KS.toIndBase.lparams) = IndSpec_ctorSet L KS M (MAP theta KS.toIndBase.lparams) j c` by
    (fs[AgreeOn_def] >> metis_tac[]) >>
  `appList L (IndSpec_ctorSet L KS M (MAP theta KS.toIndBase.lparams) j c) (REVERSE (fs ++ ps2)) =
   IndSpec_ctorVal L KS (MAP theta KS.toIndBase.lparams) j fs` by
    (drule_then (fn th =>
       qpat_assum `FitsVals L (IndSpec_M1 L KS M) _ (base L) (_ ++ _) (fs ++ ps2)`
         (mp_then Any (fn eq =>
           PURE_REWRITE_TAC [IndSpec_ctorSet_def, eq] >>
           simp[consList_append, readEnv_consList]) th)) appList_lamCtx) >>
  metis_tac[REVERSE_APPEND]
QED
