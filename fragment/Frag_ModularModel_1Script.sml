Theory Frag_ModularModel_1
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
  Frag_NestIotaRead_2 Frag_NestIotaRead_3 Frag_NestIotaRead_4 Frag_Holds_1

(* Lean: Fragment.dflt  ModularModel.lean:70 *)
Definition dflt_def:
  dflt (L : 'V lib) (ls : num list) = L.pt
End

(* Lean: Fragment.PropType  ModularModel.lean:73 *)
Definition PropType_def:
  PropType (L : 'V lib) M (ci : ConstInfo) <=>
    !ls. L.Mem (interp L M (valOf ci.lparams ls) (base L) ci.type) (L.univv 0)
End

(* Lean: Fragment.ConstInfo.IsStmt  ModularModel.lean:77 *)
Definition ConstInfo_IsStmt_def:
  ConstInfo_IsStmt (ci : ConstInfo) <=>
    ci.kind = ConstKind_assumed \/ (?v. ci.kind = ConstKind_defn v)
End

(* Lean: Fragment.ProofsPt  ModularModel.lean:82 *)
Definition ProofsPt_def:
  ProofsPt (L : 'V lib) EE M <=>
    !n ci. Env_findQ EE n = SOME ci ==> ConstInfo_IsStmt ci ==>
      PropType L M ci ==> M n = dflt L
End

(* Lean: Fragment.PropType.congr  ModularModel.lean:99 *)
Theorem PropType_congr:
  !L D M M' ci. IndLib L ==> Expr_Scoped D ci.lparams 0 ci.type ==>
    AgreeOn D M M' ==> (PropType L M ci <=> PropType L M' ci)
Proof
  rpt strip_tac >>
  `!c. MEM c (Expr_consts ci.type) ==> !ls. M c ls = M' c ls`
    by metis_tac[Expr_Scoped_def, AgreeOn_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!ls. interp L M (valOf ci.lparams ls) (base L) ci.type =
        interp L M' (valOf ci.lparams ls) (base L) ci.type`
    by (gen_tac >> irule interp_consts >> simp[]) >>
  simp[PropType_def]
QED

(* Lean: Fragment.defVal_eq_pt  ModularModel.lean:110 *)
Theorem defVal_eq_pt:
  !L lo env M c ci v. IndLib L /\ LevelOracle lo ==>
    EnvModel L env M ==> DefOk lo env c ci ==> ci.kind = ConstKind_defn v ==>
    PropType L M ci ==> !ls. defVal L M ci v ls = L.pt
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qpat_x_assum `DefOk lo env c ci` mp_tac >> simp[DefOk_def] >> strip_tac >> gvs[] >>
  qabbrev_tac `phi = valOf ci.lparams ls` >>
  `Sat L M phi [] (base L)` by simp[Sat_nil] >>
  `InferSem L env M phi [] v TT` by (irule infer_sound >> metis_tac[]) >>
  `InferSem L env M phi [] ci.type s` by (irule infer_sound >> metis_tac[]) >>
  `RedSem L env M phi [] s (Expr_sort u)` by (irule red_sound >> metis_tac[]) >>
  `WellDenoted L M phi (base L) ci.type /\
   L.Mem (interp L M phi (base L) ci.type) (SetLib_typeU L (Level_eval phi u))`
    by (irule Infer_mem_typeU_of >> metis_tac[]) >>
  `DefEqSem L env M phi [] TT ci.type` by (irule defeq_sound >> metis_tac[]) >>
  qpat_x_assum `InferSem L env M phi [] v TT` mp_tac >>
  simp[InferSem_def] >> disch_then (qspec_then `base L` mp_tac) >> simp[] >> strip_tac >>
  `interp L M phi (base L) TT <> L.pt` by metis_tac[SetLib_IsTy_ne_pt] >>
  `interp L M phi (base L) ci.type <> L.pt`
    by metis_tac[SetLib_IsTy_ne_pt, SetLib_IsTy_of_mem_typeU] >>
  `interp L M phi (base L) TT = interp L M phi (base L) ci.type`
    by (qpat_x_assum `DefEqSem L env M phi [] TT ci.type` mp_tac >>
        simp[DefEqSem_def] >> disch_then (qspec_then `base L` mp_tac) >> simp[]) >>
  `L.Mem (interp L M phi (base L) ci.type) (L.univv 0)`
    by (fs[PropType_def, Abbr `phi`]) >>
  gvs[defVal_def, Abbr `phi`] >>
  metis_tac[SetLib_eq_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.isSome_find?_apply  ModularModel.lean:130 *)
Theorem isSome_findQ_apply:
  !EE n. IS_SOME (Env_findQ EE n) ==>
    !d. IS_SOME (Env_findQ (Decl_apply d EE) n)
Proof
  rw[Decl_apply_eq, Env_findQ_def, ALOOKUP_APPEND] >>
  Cases_on `ALOOKUP (Decl_stores d) n` >> simp[]
QED

(* Lean: Fragment.Decl.Ok.fresh  ModularModel.lean:144 *)
Theorem Decl_Ok_fresh:
  !lo EE d. LevelOracle lo ==> Decl_Ok lo EE d ==>
    !n. MEM n (Decl_names d) ==> Env_findQ EE n = NONE
Proof
  rpt gen_tac >> disch_tac >> Cases_on `d` >>
  simp[Decl_Ok_def, Decl_names_def, DefOk_def, ThmOk_def] >>
  rename1 `IndOk lo EE SS ==> _` >> Cases_on `SS.nest` >>
  simp[IndOk_def, IndSpec_names_def, IndSpec_Ok_def, IndSpec_OkN_def] >>
  metis_tac[]
QED

(* Lean: Fragment.Checks.find?_context  ModularModel.lean:164 *)
Theorem Checks_findQ_context:
  !lo EE ds. LevelOracle lo ==> Checks lo EE ds ==>
    !n ci. Env_findQ EE n = SOME ci ==> Env_findQ (applyAll ds EE) n = SOME ci
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `ds` >> qid_spec_tac `EE` >>
  ho_match_mp_tac (Q.SPEC `lo` Checks_ind) >>
  simp[applyAll_def] >> rpt strip_tac >>
  `ALOOKUP (Decl_stores d) n = NONE` by
    (Cases_on `ALOOKUP (Decl_stores d) n` >> simp[] >>
     metis_tac[ALOOKUP_MEM, Decl_mem_names_iff, Decl_Ok_fresh, optionTheory.NOT_SOME_NONE]) >>
  first_x_assum irule >> simp[Decl_apply_eq, Env_findQ_def, ALOOKUP_APPEND] >>
  fs[Env_findQ_def]
QED

(* Lean: Fragment.lookup_of_mem_nodup  ModularModel.lean:181 *)
Theorem lookup_of_mem_nodup:
  !(l : (Name # ConstInfo) list). ALL_DISTINCT (MAP FST l) ==>
    !n e. MEM (n,e) l ==> ALOOKUP l n = SOME e
Proof
  metis_tac[ALOOKUP_ALL_DISTINCT_MEM]
QED

Theorem envCtors_empty_consts[local]:
  !SS. (IndSpec_envCtors SS Env_empty).consts =
    REVERSE (MAP (\c. (c.name, IndSpec_ctorInfo SS c)) SS.toIndBase.ctors) ++
    [(SS.toIndBase.name, IndSpec_indInfo SS)]
Proof
  gen_tac >>
  `IndSpec_envInd SS Env_empty = <| consts := [(SS.toIndBase.name, IndSpec_indInfo SS)] |>`
    by simp[IndSpec_envInd_def, Env_add_def, Env_empty_def] >>
  simp[IndSpec_envCtors_def, IndSpec_foldl_add_empty]
QED

(* Lean: Fragment.Decl.Ok.keys_nodup  ModularModel.lean:194 *)
Theorem Decl_Ok_keys_nodup:
  !lo EE d. LevelOracle lo ==> Decl_Ok lo EE d ==> ALL_DISTINCT (MAP FST (Decl_stores d))
Proof
  rpt gen_tac >> disch_tac >> Cases_on `d` >>
  simp[Decl_Ok_def, Decl_stores_def, Decl_apply_def, Env_add_def, Env_empty_def] >>
  rename1 `IndOk lo EE SS ==> _` >> Cases_on `SS.nest` >>
  simp[GSYM Env_empty_def, IndOk_def, IndSpec_install_def, IndSpec_installN_def,
       envCtors_empty_consts, Env_add_def] >>
  simp[MAP_APPEND, MAP_REVERSE, MAP_MAP_o, MEM_REVERSE,
       combinTheory.o_DEF, ALL_DISTINCT_APPEND] >>
  strip_tac >> fs[IndSpec_Ok_def, IndSpec_OkN_def] >> metis_tac[]
QED

(* Lean: Fragment.Checks.find?_of_stores  ModularModel.lean:230 *)
Theorem Checks_findQ_of_stores:
  !lo EE ds. LevelOracle lo ==> Checks lo EE ds ==>
    !d n ci. MEM d ds ==> MEM (n,ci) (Decl_stores d) ==>
      Env_findQ (applyAll ds EE) n = SOME ci
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `ds` >> qid_spec_tac `EE` >>
  ho_match_mp_tac (Q.SPEC `lo` Checks_strongind) >>
  simp[applyAll_def] >> rpt strip_tac >> gvs[] >| [
    `ALOOKUP (Decl_stores d) n = SOME ci`
      by metis_tac[lookup_of_mem_nodup, Decl_Ok_keys_nodup] >>
    `Env_findQ (Decl_apply d EE) n = SOME ci`
      by simp[Decl_apply_eq, Env_findQ_def, ALOOKUP_APPEND] >>
    metis_tac[Checks_findQ_context],
    metis_tac[]
  ]
QED

(* Lean: Fragment.ind_stores_not_stmt  ModularModel.lean:244 *)
Theorem ind_stores_not_stmt:
  !SS n e. ALOOKUP (Decl_stores (Decl_ind SS)) n = SOME e ==> ~ConstInfo_IsStmt e
Proof
  rpt strip_tac >> drule ALOOKUP_MEM >>
  Cases_on `SS.nest` >>
  simp[Decl_stores_def, Decl_apply_def, IndSpec_install_def, IndSpec_installN_def,
       envCtors_empty_consts, Env_add_def, MEM_MAP] >>
  fs[ConstInfo_IsStmt_def] >> rpt strip_tac >>
  gvs[IndSpec_indInfo_def, IndSpec_ctorInfo_def, IndSpec_recInfo_def,
      IndSpec_recInfoN_def, IndSpec_rec1Info_def]
QED
