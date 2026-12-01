Theory Frag_NestScope_3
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

Libs intLib

(* Lean: Fragment.IndSpec.ctxClosedAt_ruleCtxN  NestScope.lean:482 *)
Theorem IndSpec_ctxClosedAt_ruleCtxN:
  !SS lo env' N c b TT. LevelOracle lo ==>
    Infer lo env' [] (Expr_mkPis (IndSpec_ruleCtxN SS N c) b) TT ==>
    Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N c)
Proof
  rpt strip_tac >>
  drule_all Infer_closedAt >> simp[Expr_closedAt_mkPis_iff]
QED

(* Lean: Fragment.IndSpec.closedAt_ruleLamN  NestScope.lean:489 *)
Theorem IndSpec_closedAt_ruleLamN:
  !SS env N c i. i < LENGTH c.fields + IndSpec_oN SS N + IndSpec_nP SS ==>
    (!kf. MEM kf (CtorSpec_recFields c) ==>
          IndSpec_fieldScoped SS env (FST kf) (SND kf) /\ FST kf < LENGTH c.fields) ==>
    Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N c) ==>
    Expr_closedAt 0 (Expr_mkLams (IndSpec_ruleCtxN SS N c)
      (Expr_mkAppN (Expr_bvar i) (Expr_varsAt 0 (LENGTH c.fields) ++
        MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf))
            (CtorSpec_recFields c))))
Proof
  rpt gen_tac >> rpt disch_tac >> irule Expr_closedAt_mkLams >>
  simp[IndSpec_length_ruleCtxN] >> irule Expr_closedAt_mkAppN >>
  simp[Expr_closedAt_def, MEM_APPEND, MEM_MAP] >> rpt strip_tac
  >- (qspecl_then [`IndSpec_nP SS + (LENGTH c.fields + IndSpec_oN SS N)`,
                  `0`, `LENGTH c.fields`] irule Expr_closedAt_varsAt >>
      simp[] >> intLib.ARITH_TAC)
  >> gvs[] >> qpat_x_assum `!kf. _` (qspec_then `kf` mp_tac) >>
  simp[] >> strip_tac >> `FST kf <= LENGTH c.fields` by intLib.ARITH_TAC >>
  mp_tac (Q.SPECL [`SS`,`env`,`N`,`FST (kf:num # Field)`,
                   `SND (kf:num # Field)`] IndSpec_closedAt_ihValN) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `LENGTH c.fields` mp_tac) >>
  `LENGTH c.fields + IndSpec_oN SS N + IndSpec_nP SS =
   IndSpec_nP SS + (LENGTH c.fields + IndSpec_oN SS N)` by intLib.ARITH_TAC >>
  asm_rewrite_tac []
QED

(* Lean: Fragment.IndSpec.closedAt_ruleRhsN  NestScope.lean:510 *)
Theorem IndSpec_closedAt_ruleRhsN:
  !SS env. IndSpec_Scoped SS env ==> !N c. MEM c SS.toIndBase.ctors ==>
    !j. Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N c) ==>
        Expr_closedAt 0 (IndSpec_ruleRhsN SS N c j)
Proof
  rpt strip_tac >> simp[IndSpec_ruleRhsN_def] >>
  irule (Q.SPECL [`SS`,`env`] IndSpec_closedAt_ruleLamN) >>
  simp[IndSpec_oN_eq] >> metis_tac[IndSpec_fieldScoped_of_mem_recFields]
QED

(* Lean: Fragment.IndSpec.closedAt_rule1Rhs  NestScope.lean:519 *)
Theorem IndSpec_closedAt_rule1Rhs:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==>
    !c. MEM c N.K.ctors ==>
    !j. Expr_CtxClosedAt 0 (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) ==>
        Expr_closedAt 0 (IndSpec_rule1Rhs SS N c j)
Proof
  rpt strip_tac >> simp[IndSpec_rule1Rhs_def] >>
  irule (Q.SPECL [`SS`,`env`] IndSpec_closedAt_ruleLamN) >>
  simp[IndSpec_oN_eq] >> metis_tac[IndSpec_classCtor_recField_scoped]
QED

Theorem NestScope_varsAt_no_consts:
  !d oo n. ~MEM d (FLAT (MAP Expr_consts (Expr_varsAt oo n)))
Proof
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP] >> drule_then (fn th => fs[th]) Expr_consts_varsAt
QED

Theorem NestScope_scoped_installed:
  !SS N env ps k e d.
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    Expr_Scoped env ps k e ==> MEM d (Expr_consts e) ==>
    IS_SOME (Env_findQ (IndSpec_installN SS N env) d)
Proof
  rpt gen_tac >> disch_tac >>
  drule_then ASSUME_TAC IndSpec_findQ_mono_installN >>
  simp[Expr_Scoped_def] >> rpt strip_tac >>
  qpat_x_assum `!c. MEM c _ ==> IS_SOME _` (qspec_then `d` mp_tac) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.consts_ihValN  NestScope.lean:529 *)
Theorem IndSpec_consts_ihValN:
  !SS N env.
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !k f. IndSpec_fieldScoped SS env k f ==>
    !nF k' d. MEM d (Expr_consts (IndSpec_ihValN SS N nF k' f)) ==>
      IS_SOME (Env_findQ (IndSpec_installN SS N env) d)
Proof
  rpt strip_tac >> drule_then ASSUME_TAC NestScope_scoped_installed >>
  `IS_SOME (Env_findQ (IndSpec_installN SS N env) SS.toIndBase.recName)` by
    (simp[IndSpec_installN_findQ] >> IF_CASES_TAC >> simp[]) >>
  Cases_on `f` >> fs[IndSpec_ihValN_def, Expr_consts_def]
  >- (drule Expr_consts_mkLams >>
      simp[Expr_consts_mkAppN, Expr_consts_def, NestScope_varsAt_no_consts,
           MEM_FLAT, MEM_MAP, Expr_consts_atCtx, PULL_EXISTS] >>
      strip_tac >> gvs[]
      >- (fs[IndSpec_fieldScoped_def] >> metis_tac[])
      >> drule Expr_mem_liftCtx >> strip_tac >>
      gvs[Expr_consts_atCtx, IndSpec_fieldScoped_def] >> metis_tac[])
  >> fs[Expr_consts_mkAppN, Expr_consts_def, NestScope_varsAt_no_consts,
        IndSpec_installN_findQ]
QED

(* Lean: Fragment.IndSpec.consts_ruleLamN  NestScope.lean:592 *)
Theorem IndSpec_consts_ruleLamN:
  !SS lo N env. LevelOracle lo ==>
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !c i. (!kf. MEM kf (CtorSpec_recFields c) ==> IndSpec_fieldScoped SS env (FST kf) (SND kf)) ==>
    !b TT. Infer lo (IndSpec_envCtors SS env) [] (Expr_mkPis (IndSpec_ruleCtxN SS N c) b) TT ==>
    !d. MEM d (Expr_consts (Expr_mkLams (IndSpec_ruleCtxN SS N c)
      (Expr_mkAppN (Expr_bvar i) (Expr_varsAt 0 (LENGTH c.fields) ++
        MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf))
            (CtorSpec_recFields c))))) ==>
      IS_SOME (Env_findQ (IndSpec_installN SS N env) d)
Proof
  rpt strip_tac >> drule_then ASSUME_TAC IndSpec_consts_ihValN >>
  drule Expr_consts_mkLams >>
  simp[Expr_consts_mkAppN, Expr_consts_def, NestScope_varsAt_no_consts,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >> strip_tac
  >- metis_tac[]
  >> irule IndSpec_isSome_findQ_installN >>
  metis_tac[Infer_consts, Expr_consts_mkPis_of]
QED

(* Lean: Fragment.IndSpec.consts_ruleRhsN  NestScope.lean:615 *)
Theorem IndSpec_consts_ruleRhsN:
  !SS env lo. LevelOracle lo ==> IndSpec_Scoped SS env ==>
    !N. (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                    MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !c. MEM c SS.toIndBase.ctors ==>
    !j TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT ==>
    !d. MEM d (Expr_consts (IndSpec_ruleRhsN SS N c j)) ==>
      IS_SOME (Env_findQ (IndSpec_installN SS N env) d)
Proof
  rpt strip_tac >>
  fs[IndSpec_ruleRhsN_def, IndSpec_ruleTypeN_def] >>
  irule (Q.SPECL [`SS`,`lo`,`N`,`env`] IndSpec_consts_ruleLamN) >>
  simp[] >> metis_tac[IndSpec_fieldScoped_of_mem_recFields]
QED

(* Lean: Fragment.IndSpec.consts_rule1Rhs  NestScope.lean:626 *)
Theorem IndSpec_consts_rule1Rhs:
  !SS env lo. LevelOracle lo ==> IndSpec_Scoped SS env ==>
    !N. SS.nest = SOME N ==>
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==>
    !c. MEM c N.K.ctors ==>
    !j TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rule1Type SS N c) TT ==>
    !d. MEM d (Expr_consts (IndSpec_rule1Rhs SS N c j)) ==>
      IS_SOME (Env_findQ (IndSpec_installN SS N env) d)
Proof
  rpt strip_tac >>
  fs[IndSpec_rule1Rhs_def, IndSpec_rule1Type_def] >>
  irule (Q.SPECL [`SS`,`lo`,`N`,`env`] IndSpec_consts_ruleLamN) >>
  simp[] >> metis_tac[IndSpec_classCtor_recField_scoped]
QED
