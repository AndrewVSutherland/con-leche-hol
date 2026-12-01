Theory Frag_Main_1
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
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_Modular_1 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4
  Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3
  Frag_IndRec_1 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2
  Frag_NestSem_3 Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2
  Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1
  Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1
  Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7
  Frag_NestRead_8 Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5
  Frag_InstallInd_6 Frag_NestScope_1 Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_IotaRead_1 Frag_IotaRead_2 Frag_IotaRead_3
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_InstallThm_1 Frag_InstallThm_2 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3
  Frag_NestIota_4 Frag_NestIota_5 Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9
  Frag_NestIota_10 Frag_NestIota_11 Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15
  Frag_NestIota_16 Frag_NestIota_17 Frag_NestIota_18 Frag_NestIota_19 Frag_NestInstall_1 Frag_NestIotaRead_1
  Frag_NestIotaRead_2 Frag_NestIotaRead_3 Frag_NestIotaRead_4 Frag_Holds_1 Frag_ModularModel_1
  Frag_ModularModel_2

(* Lean: Fragment.model_exists  Main.lean:43 *)
Theorem model_exists:
  !(L : 'V lib) lo ds.
    IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds ==>
    ?M. IsModel L M (constantsOf ds)
Proof
  rpt strip_tac >>
  `?M'. Holds L (applyAll ds Env_empty) M'` by
    (`BlockModel L Env_empty (\n ls. L.pt)` by simp[BlockModel_empty] >>
     `ProofsPt L Env_empty (\n ls. L.pt)` by
       simp[ProofsPt_def, Env_findQ_def, Env_empty_def] >>
     `Holds L Env_empty (\n ls. L.pt)` by simp[Holds_empty] >>
     metis_tac[Checks_blockModel, Env_Scoped_empty]) >>
  qexists_tac `M'` >>
  rw[IsModel_def, constantsOf_def] >>
  fs[Holds_def] >>
  first_x_assum irule >>
  metis_tac[Checks_findQ_of_stores]
QED
