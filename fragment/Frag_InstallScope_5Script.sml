Theory Frag_InstallScope_5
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
  Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4

(* Lean: Fragment.Env.Scoped.foldl_ctors  InstallScope.lean:755 *)
Theorem Env_Scoped_foldl_ctors:
  !SS cs env. Env_Scoped env ==> ALL_DISTINCT (MAP (\x. x.name) cs) ==>
    (!c. MEM c cs ==> Env_findQ env c.name = NONE) ==>
    (!c. MEM c cs ==> Expr_Scoped env SS.toIndBase.lparams 0 (IndSpec_ctorType SS c)) ==>
    Env_Scoped (FOLDL (\e c. Env_add e c.name (IndSpec_ctorInfo SS c)) env cs)
Proof
  gen_tac >> Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >> conj_tac
  >- (rw[Env_findQ_add] >> fs[MEM_MAP] >> metis_tac[]) >>
  conj_tac
  >- metis_tac[Expr_Scoped_add] >>
  irule Env_Scoped_add >>
  simp[IndSpec_ctorInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def]
QED

Theorem install_infer_scoped[local]:
  LevelOracle lo /\ Infer lo env [] e TT /\ Expr_lparamsIn ps e ==>
  Expr_Scoped env ps 0 e
Proof
  simp[Expr_Scoped_def] >> metis_tac[Infer_closedAt, Infer_consts, LENGTH]
QED

(* Lean: Fragment.Env.Scoped.install  InstallScope.lean:778 *)
Theorem Env_Scoped_install:
  !SS lo env. LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
    IndSpec_Ok lo SS env ==> Env_Scoped (IndSpec_install SS env)
Proof
  rpt gen_tac >> rpt disch_tac >> fs[IndSpec_Ok_def] >>
  rpt (qpat_x_assum `A /\ B` strip_assume_tac) >>
  `!c. MEM c SS.toIndBase.ctors ==> MEM c.name (MAP (\x. x.name) SS.toIndBase.ctors)`
    by (rw[MEM_MAP] >> metis_tac[]) >>
  `Env_Scoped (IndSpec_envInd SS env)` by
    (rw[IndSpec_envInd_def] >> irule Env_Scoped_add >>
     simp[IndSpec_indInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
     metis_tac[install_infer_scoped, IndSpec_lparamsIn_indType]) >>
  `Env_Scoped (IndSpec_envCtors SS env)` by
    (rw[IndSpec_envCtors_def] >> irule Env_Scoped_foldl_ctors >>
     simp[] >> conj_tac
     >- (rw[IndSpec_envInd_findQ] >> metis_tac[]) >>
     rpt strip_tac >>
     qpat_x_assum `!c. MEM c SS.toIndBase.ctors ==> (?TT u. _) /\ _`
       (drule_then strip_assume_tac) >>
     metis_tac[install_infer_scoped, IndSpec_lparamsIn_ctorType]) >>
  `IndSpec_ctorOfQ SS SS.toIndBase.recName = NONE` by
    (irule IndSpec_ctorOfQ_none >> metis_tac[]) >>
  `Env_findQ (IndSpec_envCtors SS env) SS.toIndBase.recName = NONE` by
    (simp[IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >> metis_tac[]) >>
  `!rl. MEM rl (IndSpec_rules SS) ==>
      Expr_Scoped (IndSpec_install SS env) (IndSpec_recLparams SS) 0 rl.rhs /\
      IS_SOME (Env_findQ (IndSpec_install SS env) rl.ctor)` by
    (gen_tac >> disch_tac >> drule_then strip_assume_tac IndSpec_mem_rules >>
     gvs[] >>
     `MEM c SS.toIndBase.ctors` by (fs[oEL_EQ_EL] >> metis_tac[EL_MEM]) >>
     `(?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleType SS c) TT)` by
       (qpat_x_assum `!c. MEM c SS.toIndBase.ctors ==> (?TT u. _) /\ _`
          (drule_then strip_assume_tac) >> metis_tac[]) >>
     conj_tac
     >- (rw[Expr_Scoped_def] >|
         [metis_tac[IndSpec_closedAt_ruleRhs],
          metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_consts_ruleRhs],
          metis_tac[IndSpec_lparamsIn_ruleRhs]]) >>
     `c.name <> SS.toIndBase.recName` by metis_tac[] >>
     `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
     simp[IndSpec_install_findQ, IndSpec_envCtors_findQ]) >>
  `IndSpec_install SS env = Env_add (IndSpec_envCtors SS env) SS.toIndBase.recName (IndSpec_recInfo SS)`
    by simp[IndSpec_install_def] >>
  pop_assum (fn th => SUBST1_TAC th >> RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th])) >>
  irule Env_Scoped_add >>
  fs[IndSpec_recInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
  metis_tac[install_infer_scoped, IndSpec_lparamsIn_recType]
QED
