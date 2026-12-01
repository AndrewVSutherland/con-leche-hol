Theory Frag_NestScope_4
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
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4
  Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_NestScope_1 Frag_NestScope_2
  Frag_NestScope_3

Theorem installN_infer_scoped[local]:
  LevelOracle lo /\ Infer lo env [] e TT /\ Expr_lparamsIn ps e ==>
  Expr_Scoped env ps 0 e
Proof
  strip_tac >> rw[Expr_Scoped_def]
  >- (mp_tac (Q.SPECL [`lo`,`env`,`[]`,`e`,`TT`] Infer_closedAt) >> simp[])
  >> metis_tac[Infer_consts]
QED

Theorem installN_type_scoped[local]:
  LevelOracle lo /\ Infer lo (IndSpec_envCtors SS env) [] e TT /\
    Expr_lparamsIn ps e ==> Expr_Scoped (IndSpec_installN SS N env) ps 0 e
Proof
  strip_tac >>
  `Expr_Scoped (IndSpec_envCtors SS env) ps 0 e` by
    metis_tac[installN_infer_scoped] >>
  fs[Expr_Scoped_def] >> metis_tac[IndSpec_isSome_findQ_installN]
QED

Theorem installN_scoped_ctors[local]:
  LevelOracle lo /\ Env_Scoped env /\ IndSpec_Scoped SS env /\
  ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
    MAP (\c. c.name) SS.toIndBase.ctors) /\
  (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
    MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) /\
  (?TT. Infer lo env [] (IndSpec_indType SS) TT) /\
  (!c. MEM c SS.toIndBase.ctors ==>
    ?TT. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT) ==>
  Env_Scoped (IndSpec_envCtors SS env)
Proof
  simp[ALL_DISTINCT] >> strip_tac >>
  `Env_Scoped (IndSpec_envInd SS env)` by
    (rw[IndSpec_envInd_def] >> irule Env_Scoped_add >>
     simp[IndSpec_indInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
     metis_tac[installN_infer_scoped, IndSpec_lparamsIn_indType]) >>
  rw[IndSpec_envCtors_def] >> irule Env_Scoped_foldl_ctors >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM c.name (MAP (\x. x.name) SS.toIndBase.ctors)` by metis_tac[MEM_MAP] >>
      simp[IndSpec_envInd_findQ] >> metis_tac[]) >>
  metis_tac[installN_infer_scoped, IndSpec_lparamsIn_ctorType]
QED

Theorem installN_aux_rules_scoped[local]:
  LevelOracle lo /\ IndSpec_Scoped SS env /\ SS.nest = SOME N /\
  (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
    MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) /\
  (!c. MEM c N.K.ctors ==>
    ?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rule1Type SS N c) TT) /\
  MEM rl (IndSpec_rules1 SS N) ==>
  Expr_Scoped (IndSpec_installN SS N env) (IndSpec_recLparams SS) 0 rl.rhs /\
  IS_SOME (Env_findQ (IndSpec_installN SS N env) rl.ctor)
Proof
  strip_tac >> drule IndSpec_mem_rules1 >> strip_tac >> gvs[] >>
  `MEM c N.K.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rule1Type SS N c) TT` by
    metis_tac[] >>
  conj_tac
  >- (rw[Expr_Scoped_def]
      >- (`Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c))` by
            (qpat_x_assum `Infer _ _ _ _ _` mp_tac >>
             rw[IndSpec_rule1Type_def] >> metis_tac[IndSpec_ctxClosedAt_ruleCtxN]) >>
          metis_tac[IndSpec_closedAt_rule1Rhs])
      >- metis_tac[SIMP_RULE std_ss [MEM] IndSpec_consts_rule1Rhs]
      >> metis_tac[IndSpec_lparamsIn_rule1Rhs]) >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  `IS_SOME (Env_findQ env c.name)` by
    (qpat_x_assum `IndSpec_NestScoped SS env` mp_tac >>
     simp[IndSpec_NestScoped_def] >> metis_tac[]) >>
  Cases_on `Env_findQ env c.name` >> gvs[] >>
  metis_tac[SIMP_RULE std_ss [MEM] IndSpec_findQ_mono_installN, IS_SOME_DEF]
QED

Theorem installN_main_rules_scoped[local]:
  LevelOracle lo /\ IndSpec_Scoped SS env /\ SS.nest = SOME N /\
  ALL_DISTINCT (SS.toIndBase.recName :: N.aux :: MAP (\c. c.name) SS.toIndBase.ctors) /\
  (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
    MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) /\
  (!c. MEM c SS.toIndBase.ctors ==>
    ?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT) /\
  MEM rl (IndSpec_rulesN SS N) ==>
  Expr_Scoped (IndSpec_installN SS N env) (IndSpec_recLparams SS) 0 rl.rhs /\
  IS_SOME (Env_findQ (IndSpec_installN SS N env) rl.ctor)
Proof
  strip_tac >> drule IndSpec_mem_rulesN >> strip_tac >> gvs[] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT` by
    metis_tac[] >>
  conj_tac
  >- (rw[Expr_Scoped_def]
      >- (`Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N c)` by
            (qpat_x_assum `Infer _ _ _ _ _` mp_tac >>
             rw[IndSpec_ruleTypeN_def] >> metis_tac[IndSpec_ctxClosedAt_ruleCtxN]) >>
          metis_tac[IndSpec_closedAt_ruleRhsN])
      >- metis_tac[SIMP_RULE std_ss [MEM] IndSpec_consts_ruleRhsN]
      >> metis_tac[IndSpec_lparamsIn_ruleRhsN]) >>
  `MEM c.name (MAP (\x. x.name) SS.toIndBase.ctors)` by metis_tac[MEM_MAP] >>
  fs[ALL_DISTINCT] >>
  `c.name <> N.aux /\ c.name <> SS.toIndBase.recName` by metis_tac[] >>
  `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by
    metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
  simp[IndSpec_installN_findQ, IndSpec_envCtors_findQ]
QED

(* Lean: Fragment.Env.Scoped.installN  NestScope.lean:641 *)
Theorem Env_Scoped_installN:
  !lo env SS N. LevelOracle lo ==> Env_Scoped env ==> IndSpec_OkN lo SS N env ==>
    Env_Scoped (IndSpec_install SS env)
Proof
  rpt gen_tac >> ntac 2 strip_tac >> simp[IndSpec_OkN_def] >> strip_tac >>
  `!c. MEM c SS.toIndBase.ctors ==>
       (?TT. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT) /\
       (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT)` by
    (rpt strip_tac >>
     qpat_x_assum `!c. MEM c SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `Env_Scoped (IndSpec_envCtors SS env)` by metis_tac[SIMP_RULE std_ss [MEM, ALL_DISTINCT] installN_scoped_ctors] >>
  `Expr_Scoped (IndSpec_installN SS N env) (IndSpec_recLparams SS) 0
      (IndSpec_rec1Type SS N)` by metis_tac[installN_type_scoped, IndSpec_lparamsIn_rec1Type] >>
  `Expr_Scoped (IndSpec_installN SS N env) (IndSpec_recLparams SS) 0
      (IndSpec_recTypeN SS N)` by metis_tac[installN_type_scoped, IndSpec_lparamsIn_recTypeN] >>
  simp[IndSpec_install_def, Once Env_Scoped_def] >>
  map_every qx_gen_tac [`n`,`info`] >>
  CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV IndSpec_installN_findQ))) >>
  Cases_on `n = N.aux` >> simp[]
  >- (strip_tac >> gvs[IndSpec_rec1Info_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
      metis_tac[SIMP_RULE std_ss [MEM] installN_aux_rules_scoped]) >>
  Cases_on `n = SS.toIndBase.recName` >> simp[]
  >- (strip_tac >> gvs[IndSpec_recInfoN_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
      fs[ALL_DISTINCT] >> metis_tac[SIMP_RULE std_ss [MEM, ALL_DISTINCT] installN_main_rules_scoped]) >>
  strip_tac >>
  qpat_x_assum `Env_Scoped (IndSpec_envCtors SS env)` mp_tac >>
  simp[Once Env_Scoped_def] >> disch_then (qspecl_then [`n`,`info`] mp_tac) >>
  simp[IndSpec_installN_def] >> metis_tac[Expr_Scoped_add, Env_isSome_findQ_add]
QED
