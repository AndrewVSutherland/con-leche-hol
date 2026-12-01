Theory Frag_InstallScope_2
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

(* Lean: Fragment.IndSpec.installN_find?  InstallScope.lean:252 *)
Theorem IndSpec_installN_findQ:
  !SS N env n. Env_findQ (IndSpec_installN SS N env) n =
    if n = N.aux then SOME (IndSpec_rec1Info SS N)
    else if n = SS.toIndBase.recName then SOME (IndSpec_recInfoN SS N)
    else Env_findQ (IndSpec_envCtors SS env) n
Proof
  simp[IndSpec_installN_def, Env_findQ_add]
QED

(* Lean: Fragment.IndSpec.find?_mono_envInd  InstallScope.lean:261 *)
Theorem IndSpec_findQ_mono_envInd:
  !SS env. ( !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==> !n ci. Env_findQ env n = SOME ci ==>
    Env_findQ (IndSpec_envInd SS env) n = SOME ci
Proof
  rpt strip_tac >> simp[IndSpec_envInd_findQ] >>
  IF_CASES_TAC >> simp[] >>
  qpat_x_assum `!m. _ ==> Env_findQ env m = NONE`
    (qspec_then `n` mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.find?_mono_envCtors  InstallScope.lean:270 *)
Theorem IndSpec_findQ_mono_envCtors:
  !SS env. ( !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==> !n ci. Env_findQ env n = SOME ci ==>
    Env_findQ (IndSpec_envCtors SS env) n = SOME ci
Proof
  rpt strip_tac >>
  `!c : CtorSpec. MEM c SS.toIndBase.ctors ==> c.name <> n` by
    (rpt strip_tac >> CCONTR_TAC >> fs[] >>
     `MEM n (MAP (\x : CtorSpec. x.name) SS.toIndBase.ctors)` by
       (simp[MEM_MAP] >> qexists_tac `c` >> simp[]) >>
     qpat_x_assum `!m. _ ==> Env_findQ env m = NONE`
       (qspec_then `n` mp_tac) >> simp[]) >>
  simp[IndSpec_envCtors_def,
       Q.SPEC `IndSpec_ctorInfo SS` Env_findQ_foldl_add_of_not_mem] >>
  metis_tac[IndSpec_findQ_mono_envInd]
QED

(* Lean: Fragment.IndSpec.find?_mono_install  InstallScope.lean:283 *)
Theorem IndSpec_findQ_mono_install:
  !SS. SS.nest = NONE ==> !env. ( !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE) ==> !n ci. Env_findQ env n = SOME ci ==>
    Env_findQ (IndSpec_install SS env) n = SOME ci
Proof
  rpt strip_tac >> simp[IndSpec_install_findQ] >>
  IF_CASES_TAC >-
    (qpat_x_assum `!m. _ ==> Env_findQ env m = NONE`
       (qspec_then `n` mp_tac) >> simp[]) >>
  metis_tac[IndSpec_findQ_mono_envCtors]
QED

(* Lean: Fragment.IndSpec.lparams_sub_recLparams  InstallScope.lean:300 *)
Theorem IndSpec_lparams_sub_recLparams:
  !(SS : IndSpec) p. MEM p SS.toIndBase.lparams ==> MEM p (IndSpec_recLparams SS)
Proof
  rw[IndSpec_recLparams_def] >> simp[]
QED

(* Lean: Fragment.IndSpec.ℓ_paramsIn  InstallScope.lean:307 *)
Theorem IndSpec_ell_paramsIn:
  !SS. Level_paramsIn (IndSpec_recLparams SS) (IndSpec_ell SS)
Proof
  rw[IndSpec_ell_def, IndSpec_recLparams_def, Level_paramsIn_def]
QED

(* Lean: Fragment.IndSpec.lparamsIn_const_lvls  InstallScope.lean:314 *)
Theorem IndSpec_lparamsIn_const_lvls:
  !SS c. Expr_lparamsIn SS.toIndBase.lparams (Expr_const c (IndSpec_lvls SS))
Proof
  simp[IndSpec_lvls_def, Expr_lparamsIn_const_params]
QED

(* Lean: Fragment.IndSpec.lparamsIn_const_recLvls  InstallScope.lean:318 *)
Theorem IndSpec_lparamsIn_const_recLvls:
  !SS c. Expr_lparamsIn (IndSpec_recLparams SS) (Expr_const c (IndSpec_recLvls SS))
Proof
  simp[IndSpec_recLvls_def, Expr_lparamsIn_const_params]
QED

(* Lean: Fragment.IndSpec.lparamsIn_famAt  InstallScope.lean:324 *)
Theorem IndSpec_lparamsIn_famAt:
  !SS oo es. (!e. MEM e es ==> Expr_lparamsIn SS.toIndBase.lparams e) ==> Expr_lparamsIn SS.toIndBase.lparams (IndSpec_famAt SS oo es)
Proof
  rw[IndSpec_famAt_def] >> irule Expr_lparamsIn_mkAppN >>
  simp[IndSpec_lparamsIn_const_lvls, MEM_APPEND] >>
  metis_tac[Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.lparamsIn_famVars  InstallScope.lean:334 *)
Theorem IndSpec_lparamsIn_famVars:
  !SS e. Expr_lparamsIn SS.toIndBase.lparams (IndSpec_famVars SS e)
Proof
  rw[IndSpec_famVars_def] >> irule IndSpec_lparamsIn_famAt >>
  metis_tac[Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.lparamsIn_params  InstallScope.lean:338 *)
Theorem IndSpec_lparamsIn_params:
  !SS env. IndSpec_Scoped SS env ==> !A. MEM A SS.toIndBase.params ==> Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rw[IndSpec_Scoped_def, Expr_Scoped_def, MEM_EL] >>
  metis_tac[oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.lparamsIn_indices  InstallScope.lean:344 *)
Theorem IndSpec_lparamsIn_indices:
  !SS env. IndSpec_Scoped SS env ==> !TT. MEM TT SS.toIndBase.indices ==> Expr_lparamsIn SS.toIndBase.lparams TT
Proof
  rw[IndSpec_Scoped_def, Expr_Scoped_def, MEM_EL] >>
  metis_tac[oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.lparamsIn_classArgs  InstallScope.lean:350 *)
Theorem IndSpec_lparamsIn_classArgs:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==> !oo e.
    MEM e (IndSpec_classArgs SS N oo) ==> Expr_lparamsIn SS.toIndBase.lparams e
Proof
  rpt strip_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  qpat_x_assum `IndSpec_NestScoped SS env`
    (mp_tac o Q.SPEC `N` o REWRITE_RULE [IndSpec_NestScoped_def]) >>
  simp[Expr_Scoped_def] >> strip_tac >>
  qpat_x_assum `MEM e (IndSpec_classArgs SS N oo)`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [IndSpec_classArgs_def, MEM_APPEND, MEM_MAP]) >>
  gvs[Expr_lparamsIn_liftN] >|
   [metis_tac[MEM_TAKE],
    irule IndSpec_lparamsIn_famAt >> simp[MEM_MAP] >>
      metis_tac[Expr_lparamsIn_liftN],
    metis_tac[MEM_DROP_IMP]]
QED

(* Lean: Fragment.IndSpec.lparamsIn_classTy  InstallScope.lean:363 *)
Theorem IndSpec_lparamsIn_classTy:
  !SS env. IndSpec_Scoped SS env ==> !N. SS.nest = SOME N ==> !oo. Expr_lparamsIn SS.toIndBase.lparams (IndSpec_classTy SS N oo)
Proof
  rpt strip_tac >>
  `Expr_lparamsIn SS.toIndBase.lparams (Expr_const N.K.name N.lsK)` by
    (`IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
     qpat_x_assum `IndSpec_NestScoped SS env`
       (mp_tac o Q.SPEC `N` o REWRITE_RULE [IndSpec_NestScoped_def]) >>
     simp[Expr_lparamsIn_def, EVERY_MEM]) >>
  rw[IndSpec_classTy_def] >> irule Expr_lparamsIn_mkAppN >>
  simp[] >> metis_tac[IndSpec_lparamsIn_classArgs]
QED
