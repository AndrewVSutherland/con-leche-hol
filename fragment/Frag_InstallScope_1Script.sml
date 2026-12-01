Theory Frag_InstallScope_1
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7

(* Lean: Fragment.Level.paramsIn_mono  InstallScope.lean:40 *)
Theorem Level_paramsIn_mono:
  !ps qs. (!p. MEM p ps ==> MEM p qs) ==> !l.
    Level_paramsIn ps l ==> Level_paramsIn qs l
Proof
  rpt gen_tac >> strip_tac >> Induct_on `l` >>
  simp[Level_paramsIn_def] >> metis_tac[]
QED

(* Lean: Fragment.Expr.lparamsIn_mono  InstallScope.lean:59 *)
Theorem Expr_lparamsIn_mono:
  !ps qs. (!p. MEM p ps ==> MEM p qs) ==> !e.
    Expr_lparamsIn ps e ==> Expr_lparamsIn qs e
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  simp[Expr_lparamsIn_def,EVERY_MEM] >> metis_tac[Level_paramsIn_mono]
QED

(* Lean: Fragment.Expr.lparamsIn_const_params  InstallScope.lean:82 *)
Theorem Expr_lparamsIn_const_params:
  !ps c. Expr_lparamsIn ps (Expr_const c (MAP Level_param ps))
Proof
  simp[Expr_lparamsIn_def,EVERY_MAP,EVERY_MEM,Level_paramsIn_def]
QED

(* Lean: Fragment.Expr.consts_mkPis_body  InstallScope.lean:90 *)
Theorem Expr_consts_mkPis_body:
  !Gamma b c. MEM c (Expr_consts b) ==> MEM c (Expr_consts (Expr_mkPis Gamma b))
Proof
  Induct_on `Gamma` >> simp[Expr_mkPis_def] >>
  metis_tac[Expr_consts_def,MEM_APPEND]
QED

(* Lean: Fragment.Expr.consts_mkPis_of  InstallScope.lean:98 *)
Theorem Expr_consts_mkPis_of:
  !Gamma b A c. MEM A Gamma ==> MEM c (Expr_consts A) ==>
    MEM c (Expr_consts (Expr_mkPis Gamma b))
Proof
  Induct_on `Gamma` >> simp[Expr_mkPis_def] >>
  metis_tac[Expr_consts_mkPis_body,Expr_consts_def,MEM_APPEND]
QED

Theorem InstScope_find_add:
  !env n m ci. Env_findQ (Env_add env n ci) m =
    if m = n then SOME ci else Env_findQ env m
Proof
  simp[Env_add_def,Env_findQ_def,ALOOKUP_def,EQ_SYM_EQ]
QED

(* Lean: Fragment.Env.find?_foldl_add_of_not_mem  InstallScope.lean:116 *)
Theorem Env_findQ_foldl_add_of_not_mem:
  !v n cs env. (!c : CtorSpec. MEM c cs ==> c.name <> n) ==>
    Env_findQ (FOLDL (\e c. Env_add e c.name (v c)) env cs) n = Env_findQ env n
Proof
  rpt gen_tac >> qid_spec_tac `env` >> Induct_on `cs` >>
  simp[FOLDL,InstScope_find_add] >> metis_tac[InstScope_find_add]
QED

(* Lean: Fragment.Env.find?_foldl_add_of_mem  InstallScope.lean:128 *)
Theorem Env_findQ_foldl_add_of_mem:
  !v (c : CtorSpec) cs env. ALL_DISTINCT (MAP (\x. x.name) cs) ==> MEM c cs ==>
    Env_findQ (FOLDL (\e x. Env_add e x.name (v x)) env cs) c.name = SOME (v c)
Proof
  rpt gen_tac >> qid_spec_tac `env` >> Induct_on `cs` >>
  simp[FOLDL,MEM_MAP] >> rpt strip_tac >> gvs[] >-
   (`!d. MEM d cs ==> d.name <> c.name` by metis_tac[] >>
    simp[Env_findQ_foldl_add_of_not_mem,InstScope_find_add]) >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.envInd_find?  InstallScope.lean:151 *)
Theorem IndSpec_envInd_findQ:
  !SS env n. Env_findQ (IndSpec_envInd SS env) n =
    if n = SS.toIndBase.name then SOME (IndSpec_indInfo SS) else Env_findQ env n
Proof
  simp[IndSpec_envInd_def,InstScope_find_add]
QED

Theorem InstScope_findSome_some:
  !xs f y. List_findSomeQ f xs = SOME y ==> ?x. MEM x xs /\ f x = SOME y
Proof
  Induct >> simp[List_findSomeQ_def] >> rpt gen_tac >>
  CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem InstScope_findSome_none:
  !xs f. List_findSomeQ f xs = NONE <=> !x. MEM x xs ==> f x = NONE
Proof
  Induct >> simp[List_findSomeQ_def] >> rpt gen_tac >>
  CASE_TAC >> fs[DISJ_IMP_THM,FORALL_AND_THM] >> qexists_tac `h` >> simp[]
QED

(* Lean: Fragment.IndSpec.ctorOf?_some  InstallScope.lean:157 *)
Theorem IndSpec_ctorOfQ_some:
  !SS n j c. IndSpec_ctorOfQ SS n = SOME (j,c) ==>
    oEL j SS.toIndBase.ctors = SOME c /\ c.name = n
Proof
  rw[IndSpec_ctorOfQ_def] >> drule InstScope_findSome_some >>
  disch_then strip_assume_tac >> gvs[AllCaseEqs()]
QED

(* Lean: Fragment.IndSpec.ctorOf?_of_getElem?  InstallScope.lean:174 *)
Theorem IndSpec_ctorOfQ_of_getElemQ:
  !SS j c. ALL_DISTINCT (MAP (\x. x.name) SS.toIndBase.ctors) ==>
    oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_ctorOfQ SS c.name = SOME (j,c)
Proof
  rpt strip_tac >> Cases_on `IndSpec_ctorOfQ SS c.name` >-
   (fs[IndSpec_ctorOfQ_def,InstScope_findSome_none,MEM_COUNT_LIST,IndSpec_n_def] >>
    `j < LENGTH SS.toIndBase.ctors` by fs[oEL_EQ_EL] >>
    first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
  PairCases_on `x` >> drule IndSpec_ctorOfQ_some >> strip_tac >> fs[oEL_EQ_EL] >>
  `j = x0` suffices_by simp[] >>
  qspecl_then [`MAP (\x. x.name) SS.toIndBase.ctors`, `j`, `x0`] mp_tac
    ALL_DISTINCT_EL_IMP >> simp[EL_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.ctorOf?_none  InstallScope.lean:212 *)
Theorem IndSpec_ctorOfQ_none:
  !SS n. (!c. MEM c SS.toIndBase.ctors ==> c.name <> n) ==> IndSpec_ctorOfQ SS n = NONE
Proof
  rw[IndSpec_ctorOfQ_def,InstScope_findSome_none] >>
  CASE_TAC >> gvs[] >> metis_tac[MEM_EL,oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.ctorOf?_eq_none_iff  InstallScope.lean:221 *)
Theorem IndSpec_ctorOfQ_eq_none_iff:
  !SS n. IndSpec_ctorOfQ SS n = NONE <=> !c. MEM c SS.toIndBase.ctors ==> c.name <> n
Proof
  rpt gen_tac >> eq_tac >> simp[IndSpec_ctorOfQ_none] >>
  disch_tac >> rpt strip_tac >>
  `?j. j < LENGTH SS.toIndBase.ctors /\ oEL j SS.toIndBase.ctors = SOME c`
    by metis_tac[MEM_EL,oEL_EQ_EL] >>
  fs[IndSpec_ctorOfQ_def,InstScope_findSome_none,MEM_COUNT_LIST,IndSpec_n_def] >>
  first_x_assum (qspec_then `j` mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.envCtors_find?  InstallScope.lean:229 *)
Theorem IndSpec_envCtors_findQ:
  !SS env. ALL_DISTINCT (MAP (\x. x.name) SS.toIndBase.ctors) ==> !n.
    Env_findQ (IndSpec_envCtors SS env) n =
      (case IndSpec_ctorOfQ SS n of
         SOME (j,c) => SOME (IndSpec_ctorInfo SS c)
       | NONE => Env_findQ (IndSpec_envInd SS env) n)
Proof
  rw[IndSpec_envCtors_def] >> Cases_on `IndSpec_ctorOfQ SS n` >-
   (simp[] >> irule Env_findQ_foldl_add_of_not_mem >>
    metis_tac[IndSpec_ctorOfQ_eq_none_iff]) >>
  PairCases_on `x` >> drule IndSpec_ctorOfQ_some >> strip_tac >> gvs[] >>
  irule Env_findQ_foldl_add_of_mem >> metis_tac[MEM_EL,oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.install_find?  InstallScope.lean:244 *)
Theorem IndSpec_install_findQ:
  !SS. SS.nest = NONE ==> !env n.
    Env_findQ (IndSpec_install SS env) n =
      if n = SS.toIndBase.recName then SOME (IndSpec_recInfo SS)
      else Env_findQ (IndSpec_envCtors SS env) n
Proof
  simp[IndSpec_install_def,InstScope_find_add]
QED
