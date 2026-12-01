Theory Frag_NestIota_19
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
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17
  Frag_NestIota_18

(* Lean: Fragment.IndSpec.rec_rule_law1N  NestIota.lean:2964 *)
Theorem IndSpec_rec_rule_law1N:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !j c. (oEL j N.K.ctors = SOME c) ==>
  RecRuleLawN L (IndSpec_M3N L SS M N) N.aux (IndSpec_rec1Info SS N) (NestInfo_nPK N) ((IndSpec_nP SS + 2) +
    (IndSpec_n SS + NestInfo_nK N)) (((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) + 0) <| ctor :=
    c.name; nfields := LENGTH c.fields; rhs := IndSpec_rule1Rhs SS N c j; inst := SOME (N.lsK,
    IndSpec_classArgs SS N 0); k := F |> (IndSpec_ctorInfo (NestInfo_KS N) c)
Proof
  simp[RecRuleLawN_def] >> rpt strip_tac >>
  qspecl_then [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`,`usj`,`xs`,`ys`,`j`,`c`,`NestInfo_nPK N`]
    mp_tac (MP_CANON IndSpec_rule1_core) >> simp[]
QED

(* Lean: Fragment.IndSpec.qv_of_z  NestIota.lean:2975 *)
Theorem IndSpec_qv_of_z:
  LevelOracle lo ==>
  !env SS N. IndSpec_OkN lo SS N env ==> !phi. IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==> IndSpec_qv SS
    phi
Proof
  rpt strip_tac >>
  `~SS.toIndBase.large` by metis_tac[IndSpec_z_false_of_large] >>
  simp[IndSpec_qv_def, IndSpec_ell_def, Level_eval_zero]
QED

Theorem nest19_setlib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem nest19_tag_ne[local]:
  IndLib L ==> !i x. L.pt <> L.tag i x
Proof
  simp[IndLib_def] >> metis_tac[]
QED

Theorem nest19_recCtx_fit[local]:
  IndLib L ==>
  LENGTH xs = (IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N) + IndSpec_nI SS ==>
  TeleFitV L M phi rho (IndSpec_recTypeN SS N) (xs ++ [L.pt]) ==>
  FitsVals L M phi rho (IndSpec_recCtxN SS N) (L.pt :: REVERSE xs)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nest19_setlib] >>
  `LENGTH (xs ++ [L.pt]) = LENGTH (IndSpec_recCtxN SS N)` by
    simp[IndSpec_length_recCtxN, IndSpec_oN_def, AC ADD_ASSOC ADD_COMM] >>
  fs[IndSpec_recTypeN_eq, TeleFitV_mkPis, REVERSE_APPEND]
QED

Theorem nest19_rec1Ctx_fit[local]:
  IndLib L ==>
  LENGTH xs = (IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N) ==>
  TeleFitV L M phi rho (IndSpec_rec1Type SS N) (xs ++ [L.pt]) ==>
  FitsVals L M phi rho (IndSpec_rec1Ctx SS N) (L.pt :: REVERSE xs)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nest19_setlib] >>
  `LENGTH (xs ++ [L.pt]) = LENGTH (IndSpec_rec1Ctx SS N)` by
    simp[IndSpec_length_rec1Ctx, IndSpec_oN_def, AC ADD_ASSOC ADD_COMM] >>
  fs[IndSpec_rec1Type_eq, TeleFitV_mkPis, REVERSE_APPEND]
QED

(* Lean: Fragment.IndSpec.rec_rule_slotN  NestIota.lean:2985 *)
Theorem IndSpec_rec_rule_slotN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !j c. RecRuleSlotLaw L (IndSpec_M3N L SS M N) SS.toIndBase.recName (IndSpec_recInfoN SS N) (((IndSpec_nP SS
    + 2) + (IndSpec_n SS + NestInfo_nK N)) + IndSpec_nI SS) <| ctor := c.name; nfields := LENGTH c.fields; rhs
    := IndSpec_ruleRhsN SS N c j; inst := NONE; k := F |> (IndSpec_ctorInfo SS c)
Proof
  simp[RecRuleSlotLaw_def, IndSpec_recInfoN_def] >> rpt strip_tac >>
  disj1_tac >>
  drule_then (fn th => fs[th]) TeleFitV_instL >>
  qabbrev_tac `ph = Level_substVal phi (IndSpec_recLparams SS) us` >>
  Cases_on `IndSpec_z SS (MAP ph SS.toIndBase.lparams)`
  >- (`IndSpec_qv SS ph` by metis_tac[IndSpec_qv_of_z] >>
      qspecl_then [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`] mp_tac (MP_CANON IndSpec_recSetN_eq) >>
      qunabbrev_tac `ph` >> simp[lamCtx_eq_pt, nest19_setlib, appList_pt]) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `IndSpec_Reader L SS env M ph (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) ph` by
    (qspec_then `ph` mp_tac (MP_CANON IndSpec_reader3N) >> simp[IndSpec_Reader2_def]) >>
  `FitsVals L (IndSpec_M3N L SS M N) ph rho (IndSpec_recCtxN SS N) (L.pt :: REVERSE xs)` by
    (irule nest19_recCtx_fit >> simp[]) >>
  drule_all IndSpec_fits_recCtxN_split >> strip_tac >>
  fs[] >>
  qspecl_then [`SS`,`N`,`L`,`M`,`ph`,`env`,`IndSpec_M3N L SS M N`,`ph`] mp_tac
    IndSpec_Reader_fits_recCtxN_iff >>
  simp[] >> disch_then (qspecl_then [`rho`,`L.pt`,`iss`,`minsK`,`mins`,`m1`,`m`,`ps`] mp_tac) >>
  simp[] >> strip_tac >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDepN] >>
  `IndSpec_DomsBounded L SS M (MAP ph SS.toIndBase.lparams) ps` by
    (qspecl_then [`ph`,`rho`,`ps`] mp_tac (MP_CANON IndSpec_domsBounded_ofN) >> simp[]) >>
  `IndSpec_ContOk L SS M (MAP ph SS.toIndBase.lparams) ps` by
    (qspecl_then [`ph`,`ps`] mp_tac (MP_CANON IndSpec_contOk) >> simp[]) >>
  drule_all IndSpec_mem_Fam_false >>
  disch_then (qspecl_then [`iss`,`L.pt`] mp_tac) >>
  simp[IndSpec_Mem_def, nest19_tag_ne]
QED

(* Lean: Fragment.IndSpec.rec_rule_slot1N  NestIota.lean:3016 *)
Theorem IndSpec_rec_rule_slot1N:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !j c. RecRuleSlotLaw L (IndSpec_M3N L SS M N) N.aux (IndSpec_rec1Info SS N) (((IndSpec_nP SS + 2) +
    (IndSpec_n SS + NestInfo_nK N)) + 0) <| ctor := c.name; nfields := LENGTH c.fields; rhs :=
    IndSpec_rule1Rhs SS N c j; inst := SOME (N.lsK, IndSpec_classArgs SS N 0); k := F |> (IndSpec_ctorInfo
    (NestInfo_KS N) c)
Proof
  simp[RecRuleSlotLaw_def, IndSpec_rec1Info_def] >> rpt strip_tac >>
  disj1_tac >>
  drule_then (fn th => fs[th]) TeleFitV_instL >>
  qabbrev_tac `ph = Level_substVal phi (IndSpec_recLparams SS) us` >>
  Cases_on `IndSpec_z SS (MAP ph SS.toIndBase.lparams)`
  >- (`IndSpec_qv SS ph` by metis_tac[IndSpec_qv_of_z] >>
      qspecl_then [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`] mp_tac (MP_CANON IndSpec_rec1Set_eq) >>
      qunabbrev_tac `ph` >> simp[lamCtx_eq_pt, nest19_setlib, appList_pt]) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `IndSpec_Reader L SS env M ph (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) ph` by
    (qspec_then `ph` mp_tac (MP_CANON IndSpec_reader3N) >> simp[IndSpec_Reader2_def]) >>
  `!ps'. FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps' ==>
     FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (envP L ps') SS.toIndBase.indices
       (IndSpec_memberIdx L SS M (MAP ph SS.toIndBase.lparams) N ps')` by
    (qspecl_then [`env`,`SS`,`N`,`M`,`ph`] mp_tac (MP_CANON IndSpec_memberIdx_fits) >> simp[]) >>
  `FitsVals L (IndSpec_M3N L SS M N) ph rho (IndSpec_rec1Ctx SS N) (L.pt :: REVERSE xs)` by
    (irule nest19_rec1Ctx_fit >> simp[]) >>
  drule_all IndSpec_fits_rec1Ctx_split >> strip_tac >>
  fs[] >>
  qspecl_then [`SS`,`N`,`L`,`M`,`ph`,`env`,`IndSpec_M3N L SS M N`,`ph`] mp_tac
    IndSpec_Reader_fits_rec1Ctx_iff >>
  simp[] >> disch_then (qspecl_then [`rho`,`L.pt`,`minsK`,`mins`,`m1`,`m`,`ps`] mp_tac) >>
  simp[] >> strip_tac >>
  `IndSpec_ClassLaws L SS M (MAP ph SS.toIndBase.lparams) N ps` by
    (qspecl_then [ `ph`, `ps` ] mp_tac (MP_CANON IndSpec_classLaws) >> simp[]) >>
  fs[IndSpec_ClassLaws_def, IndSpec_classAt_def] >>
  qpat_x_assum `!X. _ ==> IndSpec_ClassInv _ _ _ _ _ _ X`
    (qspec_then `IndSpec_Fam L SS M (MAP ph SS.toIndBase.lparams) ps
      (IndSpec_memberIdx L SS M (MAP ph SS.toIndBase.lparams) N ps)` mp_tac) >>
  simp[IndSpec_Fam_mem_univ, IndSpec_ClassInv_def] >>
  disch_then (qspec_then `L.pt` mp_tac) >> simp[nest19_tag_ne]
QED
