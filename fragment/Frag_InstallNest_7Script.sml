Theory Frag_InstallNest_7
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
  Frag_InstallNest_5 Frag_InstallNest_6

Theorem OkN_noRecDep_local:
  IndSpec_OkN lo SS N env ==> IndSpec_NoRecDep SS
Proof
  rw[IndSpec_NoRecDep_def] >>
  fs[IndSpec_OkN_def, IndSpec_Scoped_def] >> metis_tac[]
QED

Theorem fam_conditions_local:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==>
  BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
  !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
    (base L) SS.toIndBase.params ps ==>
    IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps /\
    IndSpec_ContOk L SS M (MAP phi SS.toIndBase.lparams) ps
Proof
  rpt strip_tac
  >- (`SetLib L` by fs[IndLib_def, UnivLib_def] >>
      `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
      metis_tac[IndSpec_domsBounded_ofN])
  >> metis_tac[IndSpec_contOk]
QED

(* Lean: Fragment.IndSpec.fam_adm  InstallNest.lean:781 *)
Theorem IndSpec_fam_adm:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps iss. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
  IndSpec_adm L SS (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) = IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss
Proof
  rpt strip_tac >>
  `IndSpec_NoRecDep SS` by metis_tac[OkN_noRecDep_local] >>
  drule_then drule IndSpec_adm_Fam >>
  disch_then irule >> metis_tac[fam_conditions_local]
QED

(* Lean: Fragment.IndSpec.fam_typeU  InstallNest.lean:791 *)
Theorem IndSpec_fam_typeU:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  !iss. L.Mem (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))
Proof
  rpt strip_tac >>
  `IndSpec_NoRecDep SS` by metis_tac[OkN_noRecDep_local] >>
  drule_then drule IndSpec_Fam_mem_typeU >>
  disch_then irule >> metis_tac[fam_conditions_local]
QED

(* Lean: Fragment.IndSpec.reader₃₀  InstallNest.lean:800 *)
Theorem IndSpec_reader30:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !M phi. (!ps iss. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
    IndSpec_adm L SS (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) = IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi
Proof
  rpt strip_tac >> rw[IndSpec_Reader_def]
  >- metis_tac[IndSpec_agree_M3N]
  >- (`SS.toIndBase.name <> SS.toIndBase.recName` by metis_tac[IndSpec_OkN_name_ne_rec] >>
      `SS.toIndBase.name <> N.aux` by metis_tac[IndSpec_OkN_name_ne_aux] >>
      `IndSpec_ctorOfQ SS SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_ctorOfQ_name] >>
      simp[IndSpec_M3N_def, IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def])
  >> res_tac
QED

(* Lean: Fragment.IndSpec.reader₃₀m  InstallNest.lean:813 *)
Theorem IndSpec_reader30m:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi
Proof
  rpt strip_tac >> irule IndSpec_reader30 >> metis_tac[IndSpec_fam_adm]
QED

(* Lean: Fragment.IndSpec.m₃N  InstallNest.lean:817 *)
Theorem IndSpec_m3N:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> EnvModel L env (IndSpec_M3N L SS M N)
Proof
  rpt strip_tac >>
  `AgreeOn env M (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_agree_M3N] >>
  metis_tac[EnvModel_transport, AgreeOn_def, BlockModel_def]
QED

(* Lean: Fragment.IndSpec.m₃N_M  InstallNest.lean:820 *)
Theorem IndSpec_m3N_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> IndSpec_M3N L SS M N = IndSpec_M3N L SS M N
Proof
  simp[]
QED

(* Lean: Fragment.IndSpec.type_ok_indN  InstallNest.lean:822 *)
Theorem IndSpec_type_ok_indN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
  WellDenoted L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
  SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
  L.Mem (IndSpec_M3N L SS M N SS.toIndBase.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))
Proof
  strip_tac >> rpt disch_tac >> rpt gen_tac >> disch_tac >> fs[IndSpec_indInfo_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `EnvModel L env (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_m3N] >>
  `?TT. Infer lo env [] (IndSpec_indType SS) TT` by metis_tac[IndSpec_OkN_def] >>
  qabbrev_tac `ph = Level_substVal phi SS.toIndBase.lparams ls` >>
  `InferSem L env (IndSpec_M3N L SS M N) ph [] (IndSpec_indType SS) TT` by
    metis_tac[infer_sound] >>
  `Sat L (IndSpec_M3N L SS M N) ph [] rho` by simp[Sat_nil] >>
  `WellDenoted L (IndSpec_M3N L SS M N) ph rho (IndSpec_indType SS)` by
    metis_tac[InferSem_def] >>
  `IndSpec_Reader L SS env M ph (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) ph` by
    metis_tac[IndSpec_reader30m] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `MAP ph SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
    metis_tac[Abbr `ph`, IndSpec_lparams_map_substValN] >>
  `!ps iss. FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
    L.Mem (IndSpec_Fam L SS M (MAP ph SS.toIndBase.lparams) ps iss) (SetLib_typeU L (IndSpec_u0 SS (MAP ph SS.toIndBase.lparams)))` by
    metis_tac[IndSpec_fam_typeU] >>
  `L.Mem (IndSpec_famSetF L SS M (MAP ph SS.toIndBase.lparams) (IndSpec_Fam L SS M))
    (interp L (IndSpec_M3N L SS M N) ph rho (IndSpec_indType SS))` by
    (imp_res_tac IndSpec_Reader_famSet_mem >> fs[]) >>
  `!ls'. IndSpec_M3N L SS M N SS.toIndBase.name ls' = IndSpec_famSetF L SS M ls' (IndSpec_Fam L SS M)` by
    fs[IndSpec_Reader_def] >>
  unabbrev_all_tac >>
  simp[WellDenoted_instL, interp_instL, IndSpec_IsTy_indType] >>
  qpat_x_assum `MAP _ _ = MAP _ _` (SUBST1_TAC o SYM) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.mIndN  InstallNest.lean:840 *)
Theorem IndSpec_mIndN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> EnvModel L (IndSpec_envInd SS env) (IndSpec_M3N L SS M N)
Proof
  rpt strip_tac >>
  `EnvModel L env (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_m3N] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `!phi. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi` by
    metis_tac[IndSpec_reader30m] >>
  `!phi ps iss. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
    L.Mem (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))` by
    metis_tac[IndSpec_fam_typeU] >>
  `IndFibLaw L (IndSpec_M3N L SS M N) SS.toIndBase.name (IndSpec_indInfo SS) (IndSpec_nP SS) (IndSpec_nI SS) SS` by
    (irule IndSpec_indFib_of_readers >> metis_tac[]) >>
  `!c ci nP nM nMin nI rules rl.
    Env_findQ env c = SOME ci ==> ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
    MEM rl rules ==> rl.ctor <> SS.toIndBase.name` by
    (qpat_x_assum `Env_Scoped _` (strip_assume_tac o REWRITE_RULE [Env_Scoped_def]) >>
     metis_tac[optionTheory.IS_SOME_DEF]) >>
  qpat_x_assum `EnvModel _ _ _` (strip_assume_tac o REWRITE_RULE [EnvModel_def]) >>
  PURE_REWRITE_TAC [EnvModel_def] >> rpt conj_tac
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ] >> metis_tac[IndSpec_type_ok_indN])
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
      metis_tac[])
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def] >>
      `rl.ctor <> SS.toIndBase.name` by metis_tac[] >>
      fs[IndSpec_envInd_findQ] >> metis_tac[])
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def] >>
      `rl.ctor <> SS.toIndBase.name` by metis_tac[] >>
      fs[IndSpec_envInd_findQ] >> metis_tac[])
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `II = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def] >> metis_tac[])
  >- (rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
      gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def] >>
      `rl.ctor <> SS.toIndBase.name` by metis_tac[] >>
      fs[IndSpec_envInd_findQ] >> metis_tac[])
  >> rpt (gen_tac ORELSE disch_tac) >> Cases_on `c = SS.toIndBase.name` >>
     gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.mIndN_M  InstallNest.lean:912 *)
Theorem IndSpec_mIndN_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> IndSpec_M3N L SS M N = IndSpec_M3N L SS M N
Proof
  simp[]
QED

(* Lean: Fragment.IndSpec.reader₃N  InstallNest.lean:914 *)
Theorem IndSpec_reader3N:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi. IndSpec_Reader2 L env SS M phi (IndSpec_M3N L SS M N) phi
Proof
  rpt strip_tac >> rw[IndSpec_Reader2_def]
  >- metis_tac[IndSpec_reader30m]
  >> `c.name <> SS.toIndBase.recName` by metis_tac[IndSpec_OkN_ctor_ne_rec] >>
  `c.name <> N.aux` by metis_tac[IndSpec_OkN_ctor_ne_aux] >>
  `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by
    metis_tac[IndSpec_ctorOfQ_of_getElemQ, IndSpec_OkN_nodup_ctors] >>
  simp[IndSpec_M3N_def, IndSpec_M2_def]
QED

(* Lean: Fragment.IndSpec.reader₂N  InstallNest.lean:920 *)
Theorem IndSpec_reader2N:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi phi'. (!n. MEM n SS.toIndBase.lparams ==> phi' n = phi n) ==>
  IndSpec_Reader2 L env SS M phi (IndSpec_M2 L SS M) phi'
Proof
  rpt strip_tac >> rw[IndSpec_Reader2_def, IndSpec_Reader_def]
  >- (`AgreeOn env M (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_agree_M3N] >>
      rw[AgreeOn_def] >>
      `Env_findQ env N.aux = NONE` by metis_tac[IndSpec_OkN_fresh, MEM] >>
      `Env_findQ env SS.toIndBase.recName = NONE` by metis_tac[IndSpec_OkN_fresh, MEM] >>
      Cases_on `c = N.aux` >> gvs[] >>
      Cases_on `c = SS.toIndBase.recName` >> gvs[] >>
      qpat_x_assum `AgreeOn _ _ _` mp_tac >> simp[AgreeOn_def, IndSpec_M3N_def] >> metis_tac[])
  >- (`IndSpec_ctorOfQ SS SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_ctorOfQ_name] >>
      simp[IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def])
  >- metis_tac[IndSpec_fam_adm]
  >> `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by
    metis_tac[IndSpec_ctorOfQ_of_getElemQ, IndSpec_OkN_nodup_ctors] >> simp[IndSpec_M2_def]
QED

(* Lean: Fragment.IndSpec.classLaws  InstallNest.lean:941 *)
Theorem IndSpec_classLaws:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi. ~IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==> !ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  IndSpec_ClassLaws L SS M (MAP phi SS.toIndBase.lparams) N ps
Proof
  rpt strip_tac >>
  `IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N` by metis_tac[IndSpec_nestFacts] >>
  `IndSpec_Scoped (NestInfo_KS N) env` by metis_tac[IndSpec_K_law] >>
  `IndSpec_NestScoped SS env` by metis_tac[IndSpec_OkN_nestScoped] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  fs[IndSpec_NestScoped_def] >> irule IndSpec_classLaws_of >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.z_false_of_large  InstallNest.lean:949 *)
Theorem IndSpec_z_false_of_large:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !phi. SS.toIndBase.large ==> ~IndSpec_z SS (MAP phi SS.toIndBase.lparams)
Proof
  rpt strip_tac >> fs[IndSpec_z_iff, IndSpec_u0_def] >>
  `lo.le (Level_succ Level_zero) SS.toIndBase.sort` by
    metis_tac[IndSpec_OkN_large_never, IndSpec_NeverProp_def] >>
  `!v. Level_eval v (Level_succ Level_zero) <= Level_eval v SS.toIndBase.sort` by
    metis_tac[LevelOracle_def] >>
  pop_assum (qspec_then `IndSpec_psi SS (MAP phi SS.toIndBase.lparams)` mp_tac) >>
  simp[Level_eval_def]
QED

(* Lean: Fragment.IndSpec.z_false_of_q  InstallNest.lean:962 *)
Theorem IndSpec_z_false_of_q:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !phi phi'. ~IndSpec_qv SS phi' ==> ~IndSpec_z SS (MAP phi SS.toIndBase.lparams)
Proof
  metis_tac[IndSpec_z_false_of_large, IndSpec_large_of_q_false]
QED

(* Lean: Fragment.IndSpec.wd_ctorTypeN  InstallNest.lean:968 *)
Theorem IndSpec_wd_ctorTypeN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !c. MEM c SS.toIndBase.ctors ==> !phi rho. WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_ctorType SS c)
Proof
  metis_tac[IndSpec_mIndN, IndSpec_wd_ctorTypeN_of]
QED

(* Lean: Fragment.IndSpec.ty_ctorTypeN  InstallNest.lean:975 *)
Theorem IndSpec_ty_ctorTypeN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !c. MEM c SS.toIndBase.ctors ==> !phi rho. SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (IndSpec_ctorType SS c))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `EnvModel L (IndSpec_envInd SS env) (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_mIndN] >>
  `?TT u. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT /\
    Red lo (IndSpec_envInd SS env) [] TT (Expr_sort u)` by (fs[IndSpec_OkN_def] >> res_tac) >>
  `InferSem L (IndSpec_envInd SS env) (IndSpec_M3N L SS M N) phi [] (IndSpec_ctorType SS c) TT` by
    metis_tac[infer_sound] >>
  `RedSem L (IndSpec_envInd SS env) (IndSpec_M3N L SS M N) phi [] TT (Expr_sort u)` by
    metis_tac[red_sound] >>
  `L.Mem (interp L (IndSpec_M3N L SS M N) phi rho (IndSpec_ctorType SS c)) (SetLib_typeU L (Level_eval phi u))` by
    metis_tac[Infer_mem_typeU_of, Sat_nil] >>
  metis_tac[SetLib_IsTy_of_mem_typeU]
QED
