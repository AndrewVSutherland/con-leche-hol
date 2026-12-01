Theory Frag_InstallNest_5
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
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2 Frag_InstallNest_3 Frag_InstallNest_4

(* Lean: Fragment.IndSpec.argsFit_of  InstallNest.lean:620 *)
Theorem IndSpec_argsFit_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  !X. L.Mem X (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams))) ==>
  FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M (MAP phi SS.toIndBase.lparams) N ps X)
Proof
  rpt strip_tac
  >> drule_all IndSpec_class_reading
  >> strip_tac
  >> metis_tac[IndSpec_FitsVals_psK_replace]
QED

(* Lean: Fragment.IndSpec.nestFit  InstallNest.lean:631 *)
Theorem IndSpec_nestFit:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi. IndSpec_NestFit L SS M phi
Proof
  rpt strip_tac
  >> rw[IndSpec_NestFit_def]
  >> `SS.nest = SOME N` by fs[IndSpec_OkN_def]
  >> `N' = N` by metis_tac[SOME_11]
  >> gvs[]
  >> drule_all IndSpec_class_reading
  >> simp[]
QED

Theorem installNest_eval_map:
  LevelOracle lo /\ lo.eq (Level_subst ks us u) v /\
  LENGTH us = LENGTH ks /\ Level_paramsIn ks u ==>
  Level_eval (valOf ks (MAP (Level_eval phi) us)) u = Level_eval phi v
Proof
  strip_tac
  >> `Level_eval (Level_substVal phi ks us) u = Level_eval phi v` by
    (qpat_x_assum `LevelOracle lo` mp_tac
     >> simp[LevelOracle_def] >> strip_tac
     >> qpat_x_assum `!a b. lo.eq a b <=> _`
       (qspecl_then [`Level_subst ks us u`, `v`] mp_tac)
     >> simp[Level_eval_subst])
  >> pop_assum (SUBST1_TAC o SYM)
  >> irule Level_eval_congr
  >> qexists_tac `ks`
  >> simp[valOf_map_eval]
QED

Theorem installNest_scoped_noRecDep:
  IndSpec_Scoped SS env ==> IndSpec_NoRecDep SS
Proof
  rw[IndSpec_Scoped_def, IndSpec_NoRecDep_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.nestFacts  InstallNest.lean:638 *)
Theorem IndSpec_nestFacts:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi. IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N
Proof
  rpt strip_tac
  >> drule_all_then strip_assume_tac IndSpec_K_law
  >> `SS.nest = SOME N /\ IndSpec_Scoped SS env /\
      lo.eq (Level_subst N.K.lparams N.lsK N.K.sort) SS.toIndBase.sort` by
    fs[IndSpec_OkN_def]
  >> `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def]
  >> qpat_x_assum `IndSpec_NestScoped SS env`
    (mp_tac o Q.SPEC `N` o REWRITE_RULE [IndSpec_NestScoped_def])
  >> simp[] >> strip_tac
  >> `IndSpec_NoRecDep (NestInfo_KS N)` by
    metis_tac[installNest_scoped_noRecDep]
  >> `Level_paramsIn N.K.lparams N.K.sort` by
    (qpat_x_assum `IndSpec_Scoped (NestInfo_KS N) env` mp_tac
     >> simp[IndSpec_Scoped_def, NestInfo_KS_def, IndBase_spec_def])
  >> simp[IndSpec_NestFacts_def]
  >> conj_tac
  >- (rpt strip_tac >> drule_all IndSpec_argsFit_of >> simp[])
  >> simp[IndSpec_u0_def, IndSpec_lsK_def, IndSpec_psi_def,
          NestInfo_KS_def, IndBase_spec_def]
  >> drule_all installNest_eval_map >> simp[]
QED

(* Lean: Fragment.IndSpec.contOk  InstallNest.lean:655 *)
Theorem IndSpec_contOk:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  IndSpec_ContOk L SS M (MAP phi SS.toIndBase.lparams) ps
Proof
  rpt strip_tac
  >> `SS.nest = SOME N` by fs[IndSpec_OkN_def]
  >> `IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N` by
    (drule_all IndSpec_nestFacts >> simp[])
  >> drule_all IndSpec_contOk_of
  >> simp[]
QED
