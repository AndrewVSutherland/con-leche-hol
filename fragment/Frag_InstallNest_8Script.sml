Theory Frag_InstallNest_8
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
  Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7

(* Lean: Fragment.IndSpec.noRecDepN  InstallNest.lean:986 *)
Theorem IndSpec_noRecDepN:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_NoRecDep SS
Proof
  simp[IndSpec_NoRecDep_def] >>
  metis_tac[IndSpec_OkN_scoped, IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.type_ok_ctorN  InstallNest.lean:989 *)
Theorem IndSpec_type_ok_ctorN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !j c. oEL j SS.toIndBase.ctors = SOME c ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_ctorInfo SS c).lparams ==>
  WellDenoted L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type) /\
  SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type)) /\
  L.Mem (IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type))
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `MEM c SS.toIndBase.ctors` by (fs[oEL_EQ_EL] >> metis_tac[MEM_EL]) >>
  fs[IndSpec_ctorInfo_def, WellDenoted_instL, interp_instL] >>
  `MAP (Level_substVal phi SS.toIndBase.lparams ls) SS.toIndBase.lparams =
    MAP (Level_eval phi) ls` by metis_tac[IndSpec_lparams_map_substValN] >>
  qabbrev_tac `ph = Level_substVal phi SS.toIndBase.lparams ls` >>
  `!p. IndSpec_Reader2 L env SS M p (IndSpec_M3N L SS M N) p`
    by metis_tac[IndSpec_reader3N] >>
  `WellDenoted L (IndSpec_M3N L SS M N) ph rho (IndSpec_ctorType SS c)`
    by metis_tac[IndSpec_wd_ctorTypeN] >>
  `SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) ph rho (IndSpec_ctorType SS c))`
    by metis_tac[IndSpec_ty_ctorTypeN] >>
  asm_rewrite_tac[] >>
  `IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) ls) =
     IndSpec_ctorSet L SS M (MAP (Level_eval phi) ls) j c`
    by (first_x_assum (qspec_then `ph` mp_tac) >> simp[IndSpec_Reader2_def]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `MAP ph _ = _` (fn th => rewrite_tac [GSYM th]) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_NestFit L SS M ph` by metis_tac[IndSpec_nestFit] >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDepN] >>
  `!ps. FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L)
         SS.toIndBase.params ps ==> IndSpec_DomsBounded L SS M (MAP ph SS.toIndBase.lparams) ps`
    by (rpt strip_tac >>
        `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
        metis_tac[IndSpec_domsBounded_ofN]) >>
  `!ps. FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L)
         SS.toIndBase.params ps ==> IndSpec_ContOk L SS M (MAP ph SS.toIndBase.lparams) ps`
    by metis_tac[IndSpec_contOk] >>
  irule IndSpec_Reader2_ctorSet_mem >> simp[] >> qexists_tac `env` >> simp[]
QED

Theorem envInd_rec_ctorOf_none:
  LevelOracle lo /\ IndSpec_OkN lo SS N env /\ Env_Scoped env /\
  Env_findQ (IndSpec_envInd SS env) nm = SOME ci /\
  ci.kind = ConstKind_recursor nP nM nMin nI rules /\ MEM rl rules ==>
  IndSpec_ctorOfQ SS rl.ctor = NONE
Proof
  strip_tac >>
  `Env_findQ env nm = SOME ci` by
    (Cases_on `nm = SS.toIndBase.name` >>
     gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def]) >>
  `IS_SOME (Env_findQ env rl.ctor)` by
    (qpat_x_assum `Env_Scoped env` mp_tac >> simp[Env_Scoped_def] >>
     disch_then (qspecl_then [`nm`, `ci`] mp_tac) >> simp[] >> metis_tac[]) >>
  irule IndSpec_ctorOfQ_none >> rpt strip_tac >>
  `MEM rl.ctor (MAP (\d. d.name) SS.toIndBase.ctors)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  `Env_findQ env rl.ctor = NONE` by
    (drule IndSpec_OkN_fresh >> disch_then drule >> simp[]) >>
  gvs[]
QED

(* Lean: Fragment.IndSpec.mCtorsN  InstallNest.lean:1009 *)
Theorem IndSpec_mCtorsN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envInd SS env) (IndSpec_M3N L SS M N)` by
    metis_tac[IndSpec_mIndN] >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by
    metis_tac[IndSpec_OkN_nodup_ctors] >>
  `!nm. Env_findQ (IndSpec_envCtors SS env) nm =
      (case IndSpec_ctorOfQ SS nm of
        NONE => Env_findQ (IndSpec_envInd SS env) nm
      | SOME (j,d) => SOME (IndSpec_ctorInfo SS d))` by
    simp[IndSpec_envCtors_findQ] >>
  qpat_x_assum `EnvModel L _ _` (strip_assume_tac o REWRITE_RULE [EnvModel_def]) >>
  PURE_REWRITE_TAC [EnvModel_def] >>
  rpt conj_tac >> rpt gen_tac >>
  rename1 `Env_findQ (IndSpec_envCtors SS env) nm = SOME ci ==> _` >>
  (Cases_on `IndSpec_ctorOfQ SS nm` >-
    (fs[] >> rpt strip_tac >>
     TRY (qpat_assum `MEM rl rules` (fn _ => ALL_TAC) >>
          `IndSpec_ctorOfQ SS rl.ctor = NONE` by
           (mp_tac (Q.INST [`nP` |-> `numParams`, `nM` |-> `numMotives`,
                            `nMin` |-> `numMinors`, `nI` |-> `numIndices`]
                            envInd_rec_ctorOf_none) >> simp[])) >>
     fs[] >> metis_tac[]) >>
   PairCases_on `x` >>
   drule_then strip_assume_tac IndSpec_ctorOfQ_some >>
   fs[] >> disch_tac >> gvs[] >>
   ((simp[IndSpec_ctorInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >> NO_TAC) ORELSE
    (mp_tac IndSpec_type_ok_ctorN >> simp[] >>
     disch_then (qspecl_then [`x0`, `x1`] mp_tac) >> simp[])))
QED

(* Lean: Fragment.IndSpec.mCtorsN_M  InstallNest.lean:1120 *)
Theorem IndSpec_mCtorsN_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> IndSpec_M3N L SS M N = IndSpec_M3N L SS M N
Proof
  simp[]
QED

Theorem nest_infer_nil_wd:
  !L env M phi lo e rho.
    IndLib L /\ LevelOracle lo /\ EnvModel L env M /\
    (?TT. Infer lo env [] e TT) ==> WellDenoted L M phi rho e
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `InferSem L env M phi [] e TT` by metis_tac[infer_sound] >>
  fs[InferSem_def] >> metis_tac[Sat_nil]
QED

(* Lean: Fragment.IndSpec.wd_recTypeN  InstallNest.lean:1122 *)
Theorem IndSpec_wd_recTypeN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi rho. WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_recTypeN SS N)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
    metis_tac[IndSpec_mCtorsN] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_recTypeN SS N) TT` by
    (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
     simp[IndSpec_OkN_def] >> metis_tac[]) >>
  metis_tac[nest_infer_nil_wd]
QED

(* Lean: Fragment.IndSpec.wd_rec1Type  InstallNest.lean:1128 *)
Theorem IndSpec_wd_rec1Type:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi rho. WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_rec1Type SS N)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
    metis_tac[IndSpec_mCtorsN] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rec1Type SS N) TT` by
    (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
     simp[IndSpec_OkN_def] >> metis_tac[]) >>
  metis_tac[nest_infer_nil_wd]
QED

(* Lean: Fragment.IndSpec.wd_ruleTypeN  InstallNest.lean:1133 *)
Theorem IndSpec_wd_ruleTypeN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !c. MEM c SS.toIndBase.ctors ==> !phi rho. WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_ruleTypeN SS N c)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
    metis_tac[IndSpec_mCtorsN] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT` by
    (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
     simp[IndSpec_OkN_def] >> metis_tac[]) >>
  metis_tac[nest_infer_nil_wd]
QED

(* Lean: Fragment.IndSpec.wd_rule1Type  InstallNest.lean:1139 *)
Theorem IndSpec_wd_rule1Type:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !c. MEM c N.K.ctors ==> !phi rho. WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_rule1Type SS N c)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
    metis_tac[IndSpec_mCtorsN] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rule1Type SS N c) TT` by
    (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
     simp[IndSpec_OkN_def] >> metis_tac[]) >>
  metis_tac[nest_infer_nil_wd]
QED
