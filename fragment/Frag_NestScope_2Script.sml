Theory Frag_NestScope_2
Libs intLib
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
  Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_NestScope_1

Theorem nest_lparams_app:
  !ps xs f. Expr_lparamsIn ps (Expr_mkAppN f xs) <=>
    Expr_lparamsIn ps f /\ (!a. MEM a xs ==> Expr_lparamsIn ps a)
Proof
  rewrite_tac[Expr_mkAppN_def] >> gen_tac >> Induct >> simp[Expr_lparamsIn_def] >> metis_tac[]
QED

Theorem nest_lparams_pis:
  !ps G b. Expr_lparamsIn ps (Expr_mkPis G b) <=>
    (!A. MEM A G ==> Expr_lparamsIn ps A) /\ Expr_lparamsIn ps b
Proof
  gen_tac >> Induct >> simp[Expr_mkPis_def, Expr_lparamsIn_def] >> metis_tac[]
QED

Theorem nest_lparams_lams:
  !ps G b. Expr_lparamsIn ps (Expr_mkLams G b) <=>
    (!A. MEM A G ==> Expr_lparamsIn ps A) /\ Expr_lparamsIn ps b
Proof
  gen_tac >> Induct >> simp[Expr_mkLams_def, Expr_lparamsIn_def] >> metis_tac[]
QED

Theorem nest_lparams_mono:
  !SS e. Expr_lparamsIn SS.toIndBase.lparams e ==>
    Expr_lparamsIn (IndSpec_recLparams SS) e
Proof
  metis_tac[Expr_lparamsIn_mono, IndSpec_lparams_sub_recLparams]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ihCtxAt  NestScope.lean:249 *)
Theorem IndSpec_lparamsIn_ihCtxAt:
  !SS env c.
    (!kf. MEM kf (CtorSpec_recFields c) ==> IndSpec_fieldScoped SS env (FST kf) (SND kf)) ==>
    !oo A. MEM A (IndSpec_ihCtxAt c oo) ==> Expr_lparamsIn (IndSpec_recLparams SS) A
Proof
  rpt strip_tac >> drule IndSpec_mem_ihCtxAt >> rpt strip_tac >> gvs[] >>
  metis_tac[IndSpec_lparamsIn_ihTy]
QED

(* Lean: Fragment.IndSpec.lparamsIn_minorTyN  NestScope.lean:258 *)
Theorem IndSpec_lparamsIn_minorTyN:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==>
    !j. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_minorTyN SS c j)
Proof
  rpt strip_tac >>
  simp[IndSpec_minorTyN_def, nest_lparams_pis, nest_lparams_app, MEM_APPEND,
       MEM_MAP, PULL_EXISTS, Expr_lparamsIn_atCtx, Expr_lparamsIn_def] >>
  rpt strip_tac
  >- (irule (Q.SPECL [`SS`, `env`, `c`] IndSpec_lparamsIn_ihCtxAt) >> simp[] >>
      metis_tac[IndSpec_fieldScoped_of_mem_recFields])
  >- metis_tac[nest_lparams_mono, IndSpec_lparamsIn_fieldCtxAt]
  >- (gvs[Expr_lparamsIn_atCtx] >> metis_tac[nest_lparams_mono, IndSpec_lparamsIn_idx]) >>
  gvs[nest_lparams_app, MEM_APPEND] >> conj_tac
  >- metis_tac[nest_lparams_mono, IndSpec_lparamsIn_const_lvls] >>
  rw[] >> metis_tac[Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.lparamsIn_minorTyK  NestScope.lean:281 *)
Theorem IndSpec_lparamsIn_minorTyK:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !j. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_minorTyK SS N c j)
Proof
  rpt strip_tac >>
  `!l. MEM l N.lsK ==> Level_paramsIn SS.toIndBase.lparams l` by
    fs[IndSpec_Scoped_def, IndSpec_NestScoped_def] >>
  `EVERY (Level_paramsIn (IndSpec_recLparams SS)) N.lsK` by
    (rw[EVERY_MEM] >> metis_tac[Level_paramsIn_mono, IndSpec_lparams_sub_recLparams]) >>
  simp[IndSpec_minorTyK_def, nest_lparams_pis, nest_lparams_app, MEM_APPEND,
       Expr_lparamsIn_def] >>
  rpt strip_tac
  >- (irule (Q.SPECL [`SS`, `env`, `IndSpec_classCtor SS N c`]
                      IndSpec_lparamsIn_ihCtxAt) >> simp[] >>
      metis_tac[IndSpec_classCtor_recField_scoped])
  >- metis_tac[nest_lparams_mono, IndSpec_lparamsIn_fieldCtxAt_classCtor]
  >> metis_tac[nest_lparams_mono, IndSpec_lparamsIn_classArgs, Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.lparamsIn_motiveTy1  NestScope.lean:305 *)
Theorem IndSpec_lparamsIn_motiveTy1:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_motiveTy1 SS N)
Proof
  simp[IndSpec_motiveTy1_def, nest_lparams_pis, Expr_lparamsIn_def, IndSpec_ell_paramsIn] >>
  metis_tac[nest_lparams_mono, IndSpec_lparamsIn_classTy]
QED

(* Lean: Fragment.IndSpec.lparamsIn_extrasN  NestScope.lean:316 *)
Theorem IndSpec_lparamsIn_extrasN:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !A. MEM A (IndSpec_extrasN SS N) ==> Expr_lparamsIn (IndSpec_recLparams SS) A
Proof
  rw[IndSpec_extrasN_def, MEM_APPEND]
  >- (drule IndSpec_mem_minorsCtxK >> rpt strip_tac >> gvs[] >>
      metis_tac[IndSpec_lparamsIn_minorTyK, oEL_EQ_EL, EL_MEM])
  >- (drule IndSpec_mem_minorsCtxN >> rpt strip_tac >> gvs[] >>
      metis_tac[IndSpec_lparamsIn_minorTyN, oEL_EQ_EL, EL_MEM])
  >> metis_tac[IndSpec_lparamsIn_motiveTy, IndSpec_lparamsIn_motiveTy1]
QED

(* Lean: Fragment.IndSpec.lparamsIn_recTypeN  NestScope.lean:329 *)
Theorem IndSpec_lparamsIn_recTypeN:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_recTypeN SS N)
Proof
  rw[IndSpec_recTypeN_def, IndSpec_recCtxN_def, nest_lparams_pis,
     nest_lparams_app, MEM_APPEND, Expr_lparamsIn_def] >>
  simp[Expr_lparamsIn_def] >>
  metis_tac[IndSpec_lparamsIn_famVars, IndSpec_lparamsIn_indicesAt,
            IndSpec_lparamsIn_extrasN, IndSpec_lparamsIn_params,
            Expr_lparamsIn_varsAt, nest_lparams_mono]
QED

(* Lean: Fragment.IndSpec.lparamsIn_rec1Type  NestScope.lean:348 *)
Theorem IndSpec_lparamsIn_rec1Type:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_rec1Type SS N)
Proof
  rw[IndSpec_rec1Type_def, IndSpec_rec1Ctx_def, nest_lparams_pis,
     nest_lparams_app, MEM_APPEND, Expr_lparamsIn_def] >>
  simp[Expr_lparamsIn_def] >>
  metis_tac[IndSpec_lparamsIn_classTy, IndSpec_lparamsIn_extrasN,
            IndSpec_lparamsIn_params, nest_lparams_mono]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ruleCtxN  NestScope.lean:364 *)
Theorem IndSpec_lparamsIn_ruleCtxN:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. (!A. MEM A (IndSpec_fieldCtxAt SS c (IndSpec_oN SS N)) ==>
             Expr_lparamsIn SS.toIndBase.lparams A) ==>
    !A. MEM A (IndSpec_ruleCtxN SS N c) ==> Expr_lparamsIn (IndSpec_recLparams SS) A
Proof
  rw[IndSpec_ruleCtxN_def, MEM_APPEND] >>
  metis_tac[IndSpec_lparamsIn_extrasN, IndSpec_lparamsIn_params, nest_lparams_mono]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ihValN  NestScope.lean:377 *)
Theorem IndSpec_lparamsIn_ihValN:
  !SS env N k f. IndSpec_fieldScoped SS env k f ==>
    !nF k'. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_ihValN SS N nF k' f)
Proof
  rpt gen_tac >> Cases_on `f` >>
  rw[IndSpec_ihValN_def, IndSpec_fieldScoped_def, Expr_Scoped_def,
     nest_lparams_app, nest_lparams_lams, Expr_lparamsIn_def,
     Level_paramsIn_def, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
  simp[Expr_lparamsIn_def, nest_lparams_app, Expr_lparamsIn_atCtx,
       SIMP_RULE (srw_ss()) [Expr_lparamsIn_def] IndSpec_lparamsIn_const_recLvls]
  >- (drule Expr_mem_liftCtx >> rpt strip_tac >> gvs[Expr_lparamsIn_atCtx] >>
      metis_tac[nest_lparams_mono])
  >> metis_tac[nest_lparams_mono, Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ruleLamN  NestScope.lean:407 *)
Theorem IndSpec_lparamsIn_ruleLamN:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c i. (!A. MEM A (IndSpec_fieldCtxAt SS c (IndSpec_oN SS N)) ==>
               Expr_lparamsIn SS.toIndBase.lparams A) ==>
    (!kf. MEM kf (CtorSpec_recFields c) ==> IndSpec_fieldScoped SS env (FST kf) (SND kf)) ==>
    Expr_lparamsIn (IndSpec_recLparams SS)
      (Expr_mkLams (IndSpec_ruleCtxN SS N c)
        (Expr_mkAppN (Expr_bvar i) (Expr_varsAt 0 (LENGTH c.fields) ++
          MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf))
              (CtorSpec_recFields c))))
Proof
  rw[nest_lparams_lams, nest_lparams_app, Expr_lparamsIn_def,
     MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
  metis_tac[IndSpec_lparamsIn_ruleCtxN, Expr_lparamsIn_varsAt, IndSpec_lparamsIn_ihValN]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ruleRhsN  NestScope.lean:425 *)
Theorem IndSpec_lparamsIn_ruleRhsN:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c SS.toIndBase.ctors ==>
    !j. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_ruleRhsN SS N c j)
Proof
  rpt strip_tac >> simp[IndSpec_ruleRhsN_def] >>
  irule (Q.SPECL [`SS`, `env`] IndSpec_lparamsIn_ruleLamN) >> simp[] >>
  metis_tac[IndSpec_lparamsIn_fieldCtxAt, IndSpec_fieldScoped_of_mem_recFields]
QED

(* Lean: Fragment.IndSpec.lparamsIn_rule1Rhs  NestScope.lean:434 *)
Theorem IndSpec_lparamsIn_rule1Rhs:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !j. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_rule1Rhs SS N c j)
Proof
  rpt strip_tac >> simp[IndSpec_rule1Rhs_def] >>
  irule (Q.SPECL [`SS`, `env`] IndSpec_lparamsIn_ruleLamN) >> simp[] >>
  metis_tac[IndSpec_lparamsIn_fieldCtxAt_classCtor, IndSpec_classCtor_recField_scoped]
QED

Theorem nest_closed_app:
  !d xs f. Expr_closedAt d (Expr_mkAppN f xs) <=>
    Expr_closedAt d f /\ (!a. MEM a xs ==> Expr_closedAt d a)
Proof
  rewrite_tac[Expr_mkAppN_def] >> gen_tac >> Induct >> simp[Expr_closedAt_def] >> metis_tac[]
QED

Theorem nest_closed_shift:
  !p nF k oo d e b. k <= nF /\ nF + oo + p + d <= b /\
    Expr_closedAt (p + k + d) e ==> Expr_closedAt b (Expr_atCtx nF k 0 oo d e)
Proof
  rpt strip_tac >>
  `Expr_closedAt ((p + k) + (nF - k + 0) + oo + d) (Expr_atCtx nF k 0 oo d e)` by
    (irule Expr_closedAt_atCtx >> simp[]) >>
  `((p + k) + (nF - k + 0) + oo + d) <= b` by intLib.ARITH_TAC >>
  metis_tac[Expr_closedAt_mono]
QED

Theorem nest_closed_vars:
  !oo n e. MEM e (Expr_varsAt oo n) ==> !b. oo + n <= b ==> Expr_closedAt b e
Proof
  metis_tac[Expr_closedAt_varsAt]
QED

(* Lean: Fragment.IndSpec.closedAt_ihValN  NestScope.lean:445 *)
Theorem IndSpec_closedAt_ihValN:
  !SS env N k f. IndSpec_fieldScoped SS env k f ==>
    !nF. k <= nF ==>
      Expr_closedAt (nF + IndSpec_oN SS N + IndSpec_nP SS) (IndSpec_ihValN SS N nF k f)
Proof
  rpt gen_tac >> Cases_on `f` >>
  rw[IndSpec_ihValN_def, IndSpec_fieldScoped_def, Expr_Scoped_def,
     Expr_closedAt_mkLams_iff, Expr_CtxClosedAt_def, Expr_length_liftCtx,
     Expr_liftCtx_getElemQ, nest_closed_app, Expr_closedAt_def,
     MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
  rw[nest_closed_app, Expr_closedAt_def] >>
  TRY (drule nest_closed_vars >> disch_then irule >> intLib.ARITH_TAC >> NO_TAC) >>
  TRY (rewrite_tac[IndSpec_oN_eq] >> intLib.ARITH_TAC >> NO_TAC) >>
  irule nest_closed_shift >> simp[] >> qexists_tac `IndSpec_nP SS` >>
  rpt conj_tac >>
  TRY (intLib.ARITH_TAC >> NO_TAC) >>
  fs[AC ADD_ASSOC ADD_COMM] >> metis_tac[]
QED
