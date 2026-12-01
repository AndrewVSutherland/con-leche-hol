Theory Frag_InstallScope_4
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1
  Frag_InstallScope_2 Frag_InstallScope_3

Libs intLib

Theorem mem_of_oEL_scope4:
  !xs i x. oEL i xs = SOME x ==> MEM x xs
Proof
  simp[oEL_EQ_EL] >> metis_tac[MEM_EL]
QED

(* Lean: Fragment.IndSpec.lparamsIn_minorsCtx  InstallScope.lean:528 *)
Theorem IndSpec_lparamsIn_minorsCtx:
  !SS env. IndSpec_Scoped SS env ==> !A. MEM A (IndSpec_minorsCtx SS) ==> Expr_lparamsIn (IndSpec_recLparams SS) A
Proof
  metis_tac[IndSpec_mem_minorsCtx, mem_of_oEL_scope4, IndSpec_lparamsIn_minorTy]
QED

(* Lean: Fragment.IndSpec.lparamsIn_indicesAt  InstallScope.lean:535 *)
Theorem IndSpec_lparamsIn_indicesAt:
  !SS env. IndSpec_Scoped SS env ==> !oo A. MEM A (IndSpec_indicesAt SS oo) ==> Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rw[IndSpec_indicesAt_def] >> drule Expr_mem_liftCtx >> strip_tac >>
  gvs[Expr_lparamsIn_liftN] >>
  metis_tac[mem_of_oEL_scope4, IndSpec_lparamsIn_indices]
QED

Theorem lparams_scope4_lift:
  !SS e. Expr_lparamsIn SS.toIndBase.lparams e ==>
         Expr_lparamsIn (IndSpec_recLparams SS) e
Proof
  metis_tac[Expr_lparamsIn_mono, IndSpec_lparams_sub_recLparams]
QED

(* Lean: Fragment.IndSpec.lparamsIn_recType  InstallScope.lean:544 *)
Theorem IndSpec_lparamsIn_recType:
  !SS env. IndSpec_Scoped SS env ==> Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_recType SS)
Proof
  rw[IndSpec_recType_def] >> irule Expr_lparamsIn_mkPis >>
  simp[MEM_APPEND, Expr_lparamsIn_def] >> conj_tac
  >~ [`Expr_lparamsIn _ (Expr_mkAppN _ _)`]
  >- (irule Expr_lparamsIn_mkAppN >> simp[Expr_lparamsIn_def, MEM_APPEND] >>
      rpt strip_tac >> gvs[Expr_lparamsIn_def] >>
      metis_tac[Expr_lparamsIn_varsAt]) >>
  rpt strip_tac >>
  metis_tac[lparams_scope4_lift,
            IndSpec_lparamsIn_famVars, IndSpec_lparamsIn_indicesAt,
            IndSpec_lparamsIn_minorsCtx, IndSpec_lparamsIn_motiveTy,
            IndSpec_lparamsIn_params]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ruleCtx  InstallScope.lean:563 *)
Theorem IndSpec_lparamsIn_ruleCtx:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !A. MEM A (IndSpec_ruleCtx SS c) ==> Expr_lparamsIn (IndSpec_recLparams SS) A
Proof
  rw[IndSpec_ruleCtx_def, MEM_APPEND] >>
  metis_tac[lparams_scope4_lift,
            IndSpec_lparamsIn_fieldCtxAt, IndSpec_lparamsIn_minorsCtx,
            IndSpec_lparamsIn_motiveTy, IndSpec_lparamsIn_params]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ihVal  InstallScope.lean:575 *)
Theorem IndSpec_lparamsIn_ihVal:
  !SS env k f. IndSpec_fieldScoped SS env k f ==> !nF k'. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_ihVal SS nF k' f)
Proof
  Cases_on `f` >> simp[IndSpec_ihVal_def, Expr_lparamsIn_def, Level_paramsIn_def] >>
  rw[IndSpec_fieldScoped_def, Expr_Scoped_def] >>
  irule Expr_lparamsIn_mkLams >> conj_tac
  >~ [`Expr_lparamsIn _ (Expr_mkAppN _ _)`]
  >- (irule Expr_lparamsIn_mkAppN >>
      simp[IndSpec_lparamsIn_const_recLvls, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> gvs[Expr_lparamsIn_def, Expr_lparamsIn_atCtx] >>
      TRY (irule Expr_lparamsIn_mkAppN >> simp[Expr_lparamsIn_def] >> rpt strip_tac) >>
      FIRST [first_assum (fn th => MATCH_ACCEPT_TAC
               (MATCH_MP (Q.SPEC `IndSpec_recLparams SS` Expr_lparamsIn_varsAt) th)),
             irule lparams_scope4_lift >> metis_tac[]]) >>
  rpt strip_tac >> drule Expr_mem_liftCtx >> strip_tac >> gvs[Expr_lparamsIn_atCtx] >>
  irule lparams_scope4_lift >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ruleRhs  InstallScope.lean:599 *)
Theorem IndSpec_lparamsIn_ruleRhs:
  !SS env. IndSpec_Scoped SS env ==> !c j. oEL j SS.toIndBase.ctors = SOME c ==> Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_ruleRhs SS c j)
Proof
  rw[IndSpec_ruleRhs_def] >>
  drule mem_of_oEL_scope4 >> strip_tac >>
  irule Expr_lparamsIn_mkLams >> conj_tac
  >~ [`Expr_lparamsIn _ (Expr_mkAppN _ _)`]
  >- (irule Expr_lparamsIn_mkAppN >> simp[Expr_lparamsIn_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >>
      metis_tac[Expr_lparamsIn_varsAt, IndSpec_lparamsIn_ihVal,
                IndSpec_fieldScoped_of_mem_recFields]) >>
  metis_tac[IndSpec_lparamsIn_ruleCtx]
QED

(* Lean: Fragment.IndSpec.length_fieldCtxAt  InstallScope.lean:613 *)
Theorem IndSpec_length_fieldCtxAt:
  !SS c oo. LENGTH (IndSpec_fieldCtxAt SS c oo) = LENGTH c.fields
Proof
  simp[IndSpec_fieldCtxAt_def, Expr_length_liftCtx, IndSpec_length_fieldCtx]
QED

(* Lean: Fragment.IndSpec.length_ruleCtx  InstallScope.lean:617 *)
Theorem IndSpec_length_ruleCtx:
  !SS c. LENGTH (IndSpec_ruleCtx SS c) = LENGTH c.fields + IndSpec_n SS + 1 + IndSpec_nP SS
Proof
  simp[IndSpec_ruleCtx_def, IndSpec_length_fieldCtxAt, IndSpec_length_minorsCtx,
       IndSpec_nP_def] >> intLib.ARITH_TAC
QED

Theorem closedAt_ihVal_move:
  !SS nF k d e b.
    IndSpec_nP SS + k + (nF - k + 0) + (IndSpec_n SS + 1) + d <= b /\
    Expr_closedAt (IndSpec_nP SS + k + d) e ==>
    Expr_closedAt b (Expr_atCtx nF k 0 (IndSpec_n SS + 1) d e)
Proof
  metis_tac[Expr_closedAt_atCtx, Expr_closedAt_mono]
QED

Theorem closedAt_varsAt_scope4:
  !n oo a. MEM a (Expr_varsAt oo n) ==> !k. oo + n <= k ==> Expr_closedAt k a
Proof
  metis_tac[Expr_closedAt_varsAt]
QED

(* Lean: Fragment.IndSpec.closedAt_ihVal  InstallScope.lean:623 *)
Theorem IndSpec_closedAt_ihVal:
  !SS env k f. IndSpec_fieldScoped SS env k f ==> !nF. k <= nF ==>
    Expr_closedAt (nF + IndSpec_n SS + 1 + IndSpec_nP SS) (IndSpec_ihVal SS nF k f)
Proof
  Cases_on `f` >> simp[IndSpec_ihVal_def, Expr_closedAt_def] >>
  rw[IndSpec_fieldScoped_def, Expr_Scoped_def] >>
  irule Expr_closedAt_mkLams >> simp[Expr_length_liftCtx] >> conj_tac
  >~ [`Expr_CtxClosedAt _ _`]
  >- (rw[Expr_CtxClosedAt_def, Expr_liftCtx_getElemQ, Expr_length_liftCtx] >>
      gvs[] >> irule closedAt_ihVal_move >> conj_tac >> TRY intLib.ARITH_TAC >>
      simp[] >> metis_tac[]) >>
  irule Expr_closedAt_mkAppN >> simp[Expr_closedAt_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[Expr_closedAt_def] >> TRY intLib.ARITH_TAC >>
  TRY (irule closedAt_ihVal_move >> conj_tac >> TRY intLib.ARITH_TAC >>
      simp[] >> metis_tac[]) >>
  TRY (irule Expr_closedAt_mkAppN >> simp[Expr_closedAt_def] >>
       TRY conj_tac >> TRY intLib.ARITH_TAC >> rpt strip_tac) >>
  drule closedAt_varsAt_scope4 >> disch_then irule >> intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.closedAt_ruleRhs  InstallScope.lean:651 *)
Theorem IndSpec_closedAt_ruleRhs:
  !SS env lo. LevelOracle lo ==> IndSpec_Scoped SS env ==> !c j. oEL j SS.toIndBase.ctors = SOME c ==> (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleType SS c) TT) ==>
    Expr_closedAt 0 (IndSpec_ruleRhs SS c j)
Proof
  rpt strip_tac >>
  drule mem_of_oEL_scope4 >> strip_tac >>
  `Expr_CtxClosedAt 0 (IndSpec_ruleCtx SS c)` by
    (imp_res_tac Infer_closedAt >> fs[IndSpec_ruleType_def, Expr_closedAt_mkPis_iff]) >>
  simp[IndSpec_ruleRhs_def] >> irule Expr_closedAt_mkLams >>
  simp[IndSpec_length_ruleCtx] >> irule Expr_closedAt_mkAppN >>
  simp[Expr_closedAt_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
  TRY conj_tac >> TRY intLib.ARITH_TAC >> rpt strip_tac >> gvs[]
  >- (drule closedAt_varsAt_scope4 >> disch_then irule >> intLib.ARITH_TAC) >>
  rename1 `MEM kf (CtorSpec_recFields c)` >>
  `IndSpec_fieldScoped SS env (FST kf) (SND kf) /\ FST kf < LENGTH c.fields` by
    metis_tac[IndSpec_fieldScoped_of_mem_recFields] >>
  drule IndSpec_closedAt_ihVal >>
  disch_then (qspec_then `LENGTH c.fields` mp_tac) >>
  impl_tac >- intLib.ARITH_TAC >> simp[]
QED

Theorem mem_consts_appN_scope4:
  !d f args. MEM d (Expr_consts (Expr_mkAppN f args)) <=>
    MEM d (Expr_consts f) \/ (?a. MEM a args /\ MEM d (Expr_consts a))
Proof
  simp[Expr_consts_mkAppN, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.consts_ihVal  InstallScope.lean:674 *)
Theorem IndSpec_consts_ihVal:
  !SS env. SS.nest = NONE ==> ( !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==> !k f. IndSpec_fieldScoped SS env k f ==> !nF k' d.
    MEM d (Expr_consts (IndSpec_ihVal SS nF k' f)) ==> IS_SOME (Env_findQ (IndSpec_install SS env) d)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  `!d. IS_SOME (Env_findQ env d) ==> IS_SOME (Env_findQ (IndSpec_install SS env) d)` by
    (rw[IS_SOME_EXISTS] >> rename1 `Env_findQ env d = SOME ci` >>
     qexists_tac `ci` >> irule IndSpec_findQ_mono_install >> simp[]) >>
  Cases_on `f` >> simp[IndSpec_ihVal_def, Expr_consts_def] >>
  rw[IndSpec_fieldScoped_def, Expr_Scoped_def] >>
  drule Expr_consts_mkLams >> disch_then (DISJ_CASES_THEN2 mp_tac strip_assume_tac)
  >- (simp[mem_consts_appN_scope4, Expr_consts_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> gvs[Expr_consts_def, Expr_consts_atCtx] >>
      TRY (simp[IndSpec_install_findQ] >> NO_TAC) >>
      TRY (qpat_x_assum `MEM _ (Expr_consts (Expr_mkAppN _ _))` mp_tac >>
           simp[mem_consts_appN_scope4, Expr_consts_def] >> rpt strip_tac) >>
      TRY (drule_then (fn th => fs[th]) Expr_consts_varsAt) >>
      qpat_x_assum `!d. IS_SOME (Env_findQ env d) ==> _` irule >>
      metis_tac[]) >>
  drule Expr_mem_liftCtx >> strip_tac >> gvs[Expr_consts_atCtx] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.consts_ruleRhs  InstallScope.lean:717 *)
Theorem IndSpec_consts_ruleRhs:
  !SS env lo. LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Scoped SS env ==> ( !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !c j. oEL j SS.toIndBase.ctors = SOME c ==> (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleType SS c) TT) ==> !d. MEM d (Expr_consts (IndSpec_ruleRhs SS c j)) ==> IS_SOME (Env_findQ (IndSpec_install SS env) d)
Proof
  rw[IndSpec_ruleRhs_def] >>
  drule mem_of_oEL_scope4 >> strip_tac >>
  drule Expr_consts_mkLams >> disch_then (DISJ_CASES_THEN2 mp_tac strip_assume_tac)
  >- (simp[mem_consts_appN_scope4, Expr_consts_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >>
      TRY (drule_then (fn th => fs[th]) Expr_consts_varsAt >> NO_TAC) >>
      rename1 `MEM kf (CtorSpec_recFields c)` >>
      `IndSpec_fieldScoped SS env (FST kf) (SND kf)` by
        metis_tac[IndSpec_fieldScoped_of_mem_recFields] >>
      metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_consts_ihVal]) >>
  simp[IndSpec_install_def] >> irule Env_isSome_findQ_add >>
  `MEM d (Expr_consts (IndSpec_ruleType SS c))` by
    (simp[IndSpec_ruleType_def] >> metis_tac[Expr_consts_mkPis_of]) >>
  metis_tac[Infer_consts]
QED

(* Lean: Fragment.IndSpec.mem_rules  InstallScope.lean:745 *)
Theorem IndSpec_mem_rules:
  !SS rl. MEM rl (IndSpec_rules SS) ==>
    ?j c. oEL j SS.toIndBase.ctors = SOME c /\ rl =
      <| ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhs SS c j;
         inst := NONE; k := IndSpec_isK SS |>
Proof
  rw[IndSpec_rules_def, MEM_MAP, MEM_COUNT_LIST, IndSpec_n_def] >>
  rename1 `j < LENGTH SS.toIndBase.ctors` >>
  qexistsl_tac [`j`, `EL j SS.toIndBase.ctors`] >>
  simp[oEL_EQ_EL, oEL_THM, List_getD_def, Option_getD_def]
QED
