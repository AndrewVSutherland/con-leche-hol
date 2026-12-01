Theory Frag_NestScope_1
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
  Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8

(* Lean: Fragment.IndSpec.fresh_of_freshN  NestScope.lean:48 *)
Theorem IndSpec_fresh_of_freshN:
  !SS env N.
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
               MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE
Proof
  simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.find?_mono_installN  NestScope.lean:60 *)
Theorem IndSpec_findQ_mono_installN:
  !SS N env.
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !n ci. Env_findQ env n = SOME ci ==> Env_findQ (IndSpec_installN SS N env) n = SOME ci
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `n <> N.aux` by (strip_tac >> gvs[] >> first_x_assum (qspec_then `N.aux` mp_tac) >> simp[]) >>
  `n <> SS.toIndBase.recName` by (strip_tac >> gvs[] >> first_x_assum (qspec_then `SS.toIndBase.recName` mp_tac) >> simp[]) >>
  simp[IndSpec_installN_findQ] >>
  drule IndSpec_fresh_of_freshN >>
  disch_then (drule_then irule o MATCH_MP IndSpec_findQ_mono_envCtors) >>
  first_assum ACCEPT_TAC
QED

(* Lean: Fragment.IndSpec.isSome_find?_installN  NestScope.lean:77 *)
Theorem IndSpec_isSome_findQ_installN:
  !SS N env n. IS_SOME (Env_findQ (IndSpec_envCtors SS env) n) ==>
    IS_SOME (Env_findQ (IndSpec_installN SS N env) n)
Proof
  rw[IndSpec_installN_def] >> metis_tac[Env_isSome_findQ_add]
QED

(* Lean: Fragment.IndSpec.oN_eq  NestScope.lean:86 *)
Theorem IndSpec_oN_eq:
  !SS N. IndSpec_oN SS N = 2 + IndSpec_n SS + NestInfo_nK N
Proof
  simp[IndSpec_oN_def]
QED

(* Lean: Fragment.IndSpec.length_ruleCtxN  NestScope.lean:88 *)
Theorem IndSpec_length_ruleCtxN:
  !SS N c. LENGTH (IndSpec_ruleCtxN SS N c) = LENGTH c.fields + IndSpec_oN SS N + IndSpec_nP SS
Proof
  simp[IndSpec_ruleCtxN_def, IndSpec_length_fieldCtxAt, IndSpec_length_extrasN, IndSpec_nP_def]
QED

(* Lean: Fragment.IndSpec.mem_ihCtxAt  NestScope.lean:95 *)
Theorem IndSpec_mem_ihCtxAt:
  !c oo A. MEM A (IndSpec_ihCtxAt c oo) ==>
    ?kf. MEM kf (CtorSpec_recFields c) /\
         ?l. A = IndSpec_ihTy (LENGTH c.fields) (FST kf) l oo (SND kf)
Proof
  rw[IndSpec_ihCtxAt_def, indexedListsTheory.MEM_MAPi] >>
  rename1 `n < LENGTH _` >>
  qexists_tac `EL n (CtorSpec_recFields c)` >>
  simp[] >> metis_tac[EL_MEM]
QED

(* Lean: Fragment.IndSpec.mem_minorsCtxN  NestScope.lean:103 *)
Theorem IndSpec_mem_minorsCtxN:
  !SS A. MEM A (IndSpec_minorsCtxN SS) ==>
    ?j c. oEL j SS.toIndBase.ctors = SOME c /\ A = IndSpec_minorTyN SS c j
Proof
  rw[IndSpec_minorsCtxN_def, MEM_MAP, MEM_COUNT_LIST, IndSpec_n_def] >>
  rename1 `j < LENGTH _` >>
  qexistsl_tac [`j`, `EL j SS.toIndBase.ctors`] >>
  simp[oEL_THM, List_getD_def, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.mem_minorsCtxK  NestScope.lean:114 *)
Theorem IndSpec_mem_minorsCtxK:
  !SS N A. MEM A (IndSpec_minorsCtxK SS N) ==>
    ?j c. oEL j N.K.ctors = SOME c /\ A = IndSpec_minorTyK SS N c j
Proof
  rw[IndSpec_minorsCtxK_def, MEM_MAP, MEM_COUNT_LIST, NestInfo_nK_def] >>
  rename1 `j < LENGTH _` >>
  qexistsl_tac [`j`, `EL j N.K.ctors`] >>
  simp[oEL_THM, List_getD_def, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.mem_rulesN  NestScope.lean:125 *)
Theorem IndSpec_mem_rulesN:
  !SS N rl. MEM rl (IndSpec_rulesN SS N) ==>
    ?j c. oEL j SS.toIndBase.ctors = SOME c /\
          rl = <| ctor := c.name; nfields := LENGTH c.fields;
                  rhs := IndSpec_ruleRhsN SS N c j; inst := NONE; k := F |>
Proof
  rw[IndSpec_rulesN_def, MEM_MAP, MEM_COUNT_LIST, IndSpec_n_def] >>
  rename1 `j < LENGTH _` >>
  qexistsl_tac [`j`, `EL j SS.toIndBase.ctors`] >>
  simp[oEL_THM, List_getD_def, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.mem_rules1  NestScope.lean:135 *)
Theorem IndSpec_mem_rules1:
  !SS N rl. MEM rl (IndSpec_rules1 SS N) ==>
    ?j c. oEL j N.K.ctors = SOME c /\
          rl = <| ctor := c.name; nfields := LENGTH c.fields;
                  rhs := IndSpec_rule1Rhs SS N c j;
                  inst := SOME (N.lsK, IndSpec_classArgs SS N 0); k := F |>
Proof
  rw[IndSpec_rules1_def, MEM_MAP, MEM_COUNT_LIST, NestInfo_nK_def] >>
  rename1 `j < LENGTH _` >>
  qexistsl_tac [`j`, `EL j N.K.ctors`] >>
  simp[oEL_THM, List_getD_def, Option_getD_def]
QED

Theorem nestScope_inputs[local]:
  !SS env N c i f.
    IndSpec_Scoped SS env /\ SS.nest = SOME N /\ MEM c N.K.ctors /\
    oEL i c.fields = SOME f ==>
    (case f of
       Field_ordinary A => A = Expr_bvar (NestInfo_memberVar N (LENGTH c.fields - 1 - i)) \/
                             ~Expr_usesVar (NestInfo_memberVar N (LENGTH c.fields - 1 - i)) A
     | Field_reflexive tele es => T
     | Field_container => F) /\
    IndSpec_fieldScoped (NestInfo_KS N) env (LENGTH c.fields - 1 - i) f /\
    LENGTH N.idx = IndSpec_nI SS /\
    (!e. MEM e N.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e) /\
    LENGTH N.lsK = LENGTH N.K.lparams /\
    (!l. MEM l N.lsK ==> Level_paramsIn SS.toIndBase.lparams l)
Proof
  rpt gen_tac >> strip_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  qpat_x_assum `IndSpec_NestScoped SS env`
    (qspec_then `N` mp_tac o REWRITE_RULE [IndSpec_NestScoped_def]) >>
  asm_rewrite_tac [] >> strip_tac >>
  `IndSpec_fieldScoped (NestInfo_KS N) env (LENGTH c.fields - 1 - i) f` by metis_tac[] >>
  asm_rewrite_tac [] >>
  qpat_x_assum `NestInfo_Positive N` (strip_assume_tac o REWRITE_RULE [NestInfo_Positive_def]) >>
  qpat_x_assum `!c. MEM c N.K.ctors ==> c.idx = [] /\ _` (qspec_then `c` mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `!i f. oEL i c.fields = SOME f ==> _` (qspecl_then [`i`, `f`] mp_tac) >>
  asm_rewrite_tac [] >> Cases_on `f` >> simp[] >> metis_tac[]
QED

Theorem nestScope_classField_oEL[local]:
  !SS N c i f. oEL i (IndSpec_classCtor SS N c).fields = SOME f ==>
    ?f0. oEL i c.fields = SOME f0 /\
         f = IndSpec_classField SS N (LENGTH c.fields - 1 - i) f0
Proof
  simp[IndSpec_classCtor_def, IndSpec_classFields_getElemQ, optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.classCtor_recField_scoped  NestScope.lean:153 *)
Theorem IndSpec_classCtor_recField_scoped:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !kf. MEM kf (CtorSpec_recFields (IndSpec_classCtor SS N c)) ==>
      IndSpec_fieldScoped SS env (FST kf) (SND kf) /\
      FST kf < LENGTH (IndSpec_classCtor SS N c).fields
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule mem_recFields >>
  simp[IndSpec_classCtor_def, IndSpec_length_classFields, IndSpec_classFields_getElemQ,
       optionTheory.OPTION_MAP_EQ_SOME] >>
  strip_tac >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - (FST kf + 1)) = FST kf` by decide_tac >>
  drule_all nestScope_inputs >> simp[] >> strip_tac >>
  Cases_on `f` >> gvs[]
  >- (simp[IndSpec_classField_def, NestInfo_isMember_def, IndSpec_fieldScoped_def,
           MEM_MAP, oEL_def, PULL_EXISTS] >>
      rw[Expr_Scoped_def, Expr_consts_liftN, Expr_lparamsIn_liftN] >>
      metis_tac[Expr_Scoped_def, Expr_closedAt_liftN, ADD_COMM])
  >- (rename1 `Field_ordinary A` >>
      `~NestInfo_isMember N (FST kf) (Field_ordinary A)` by metis_tac[IndSpec_isMember_false_of_usesVar] >>
      gvs[IndSpec_classField_def, Field_isRec_def])
  >- simp[IndSpec_classField_def, IndSpec_fieldScoped_def]
QED

(* Lean: Fragment.IndSpec.lparamsIn_classField_dom  NestScope.lean:192 *)
Theorem IndSpec_lparamsIn_classField_dom:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==> !i f. oEL i c.fields = SOME f ==>
    !k'. Expr_lparamsIn SS.toIndBase.lparams
      (IndSpec_fieldDom SS k' (IndSpec_classField SS N (LENGTH c.fields - 1 - i) f))
Proof
  rw[] >> drule_all nestScope_inputs >> strip_tac >>
  Cases_on `f` >> fs[]
  >- (simp[IndSpec_classField_def, NestInfo_isMember_def, IndSpec_fieldDom_def, Expr_mkPis_def] >>
      irule IndSpec_lparamsIn_famAt >>
      simp[MEM_MAP, PULL_EXISTS, Expr_lparamsIn_liftN] >> metis_tac[Expr_Scoped_def])
  >- (rename1 `Field_ordinary A` >>
      `~NestInfo_isMember N (LENGTH c.fields - (i + 1)) (Field_ordinary A)` by
        metis_tac[IndSpec_isMember_false_of_usesVar] >>
      simp[IndSpec_classField_def, IndSpec_fieldDom_def] >>
      irule Expr_lparamsIn_instChainAt >> conj_tac
      >- metis_tac[IndSpec_classArgs_lparamsIn']
      >- (irule Expr_lparamsIn_instL >>
          fs[IndSpec_fieldScoped_def, NestInfo_KS_def, IndBase_spec_def, Expr_Scoped_def]))
  >- (simp[IndSpec_classField_def, IndSpec_fieldDom_def] >> metis_tac[IndSpec_lparamsIn_classTy])
QED

(* Lean: Fragment.IndSpec.lparamsIn_fieldCtx_classCtor  NestScope.lean:224 *)
Theorem IndSpec_lparamsIn_fieldCtx_classCtor:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !A. MEM A (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields) ==>
      Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rw[] >> drule IndSpec_mem_fieldCtx >> strip_tac >>
  drule nestScope_classField_oEL >> strip_tac >>
  simp[IndSpec_classCtor_def, IndSpec_length_classFields] >>
  drule_all IndSpec_lparamsIn_classField_dom >> simp[]
QED

(* Lean: Fragment.IndSpec.lparamsIn_fieldCtxAt_classCtor  NestScope.lean:237 *)
Theorem IndSpec_lparamsIn_fieldCtxAt_classCtor:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !oo A. MEM A (IndSpec_fieldCtxAt SS (IndSpec_classCtor SS N c) oo) ==>
      Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rw[IndSpec_fieldCtxAt_def] >>
  drule Expr_mem_liftCtx >> simp[Expr_lparamsIn_liftN] >> strip_tac >>
  rename1 `oEL j _ = SOME B` >>
  Cases_on `j < LENGTH (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)` >>
  gvs[oEL_THM, Expr_lparamsIn_liftN] >> metis_tac[EL_MEM, IndSpec_lparamsIn_fieldCtx_classCtor]
QED
