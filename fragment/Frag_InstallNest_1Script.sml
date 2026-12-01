Theory Frag_InstallNest_1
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
  Frag_BlockModel_4

(* Lean: Fragment.IndSpec.OkN.nest  InstallNest.lean:61 *)
Theorem IndSpec_OkN_nest:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> SS.nest = SOME N
Proof
  simp[IndSpec_OkN_def]
QED

(* Lean: Fragment.IndSpec.OkN.nodup  InstallNest.lean:63 *)
Theorem IndSpec_OkN_nodup:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux :: MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  simp[IndSpec_OkN_def]
QED

(* Lean: Fragment.IndSpec.OkN.fresh  InstallNest.lean:66 *)
Theorem IndSpec_OkN_fresh:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux :: MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE
Proof
  rpt strip_tac >>
  qpat_x_assum `IndSpec_OkN _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [IndSpec_OkN_def]) >>
  disch_then (qspec_then `m` mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.OkN.freshI  InstallNest.lean:69 *)
Theorem IndSpec_OkN_freshI:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> Env_findQ env SS.toIndBase.name = NONE
Proof
  metis_tac[IndSpec_OkN_fresh, MEM]
QED

(* Lean: Fragment.IndSpec.OkN.scoped  InstallNest.lean:71 *)
Theorem IndSpec_OkN_scoped:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_Scoped SS env
Proof
  simp[IndSpec_OkN_def]
QED

(* Lean: Fragment.IndSpec.OkN.nestScoped  InstallNest.lean:73 *)
Theorem IndSpec_OkN_nestScoped:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_NestScoped SS env
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_scoped >> simp[IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.OkN.nodup_ctors  InstallNest.lean:75 *)
Theorem IndSpec_OkN_nodup_ctors:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.OkN.name_ne_rec  InstallNest.lean:78 *)
Theorem IndSpec_OkN_name_ne_rec:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> SS.toIndBase.name <> SS.toIndBase.recName
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.OkN.name_ne_aux  InstallNest.lean:82 *)
Theorem IndSpec_OkN_name_ne_aux:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> SS.toIndBase.name <> N.aux
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.OkN.rec_ne_aux  InstallNest.lean:86 *)
Theorem IndSpec_OkN_rec_ne_aux:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> SS.toIndBase.recName <> N.aux
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.OkN.ctor_ne_rec  InstallNest.lean:90 *)
Theorem IndSpec_OkN_ctor_ne_rec:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !j c. oEL j SS.toIndBase.ctors = SOME c ==> c.name <> SS.toIndBase.recName
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >>
  simp[MEM_MAP] >> metis_tac[oEL_EQ_EL, EL_MEM]
QED

(* Lean: Fragment.IndSpec.OkN.ctor_ne_aux  InstallNest.lean:96 *)
Theorem IndSpec_OkN_ctor_ne_aux:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !j c. oEL j SS.toIndBase.ctors = SOME c ==> c.name <> N.aux
Proof
  rpt strip_tac >> drule_all IndSpec_OkN_nodup >>
  simp[MEM_MAP] >> metis_tac[oEL_EQ_EL, EL_MEM]
QED

(* Lean: Fragment.IndSpec.OkN.ctorOf?_name  InstallNest.lean:102 *)
Theorem IndSpec_OkN_ctorOfQ_name:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_ctorOfQ SS SS.toIndBase.name = NONE
Proof
  rpt strip_tac >> irule IndSpec_ctorOfQ_none >>
  drule_all IndSpec_OkN_nodup >> simp[MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.OkN.ctorOf?_rec  InstallNest.lean:108 *)
Theorem IndSpec_OkN_ctorOfQ_rec:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_ctorOfQ SS SS.toIndBase.recName = NONE
Proof
  rpt strip_tac >> irule IndSpec_ctorOfQ_none >>
  drule_all IndSpec_OkN_nodup >> simp[MEM_MAP] >> metis_tac[]
QED
