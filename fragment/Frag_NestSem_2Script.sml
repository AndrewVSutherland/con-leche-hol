Theory Frag_NestSem_2
Libs intLib
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestSem_1

(* Lean: Fragment.IndSpec.interp_psK_env_congr  NestSem.lean:252 *)
Theorem IndSpec_interp_psK_env_congr:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !phi ps X Y A vs ws k. LENGTH vs = k ==> LENGTH ws = k ==>
  ~Expr_usesVar (NestInfo_memberVar N k) A ==>
  (!i. i < k ==> Expr_usesVar i A ==> consList vs (base L) i = consList ws (base L) i) ==>
  interp L M phi (consList vs (envP L (IndSpec_psK L SS M ls N ps X))) A =
  interp L M phi (consList ws (envP L (IndSpec_psK L SS M ls N ps Y))) A
Proof
  rpt strip_tac >> `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  irule interp_usesVar >> simp[] >>
  rpt strip_tac >> Cases_on `i < k`
  >- (`i < LENGTH vs /\ i < LENGTH ws` by fs[] >>
      metis_tac[consList_agree_lt]) >>
  `i = (i - k) + LENGTH vs /\ i = (i - k) + LENGTH ws` by intLib.ARITH_TAC >>
  `i - k <> NestInfo_nPK N - 1 - N.p` by
    (`N.p < NestInfo_nPK N` by fs[IndSpec_NestFacts_def,NestInfo_Positive_def] >>
     `i <> NestInfo_memberVar N k` by metis_tac[] >>
     fs[NestInfo_memberVar_def] >> intLib.ARITH_TAC) >>
  metis_tac[consList_ge,IndSpec_envP_psK_ne]
QED

(* Lean: Fragment.IndSpec.classSet_eq_Fam  NestSem.lean:280 *)
Theorem IndSpec_classSet_eq_Fam:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  IndSpec_classSet L SS M ls N ps X =
    IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) []
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `L.Mem (IndSpec_adm L SS ls X) (SetLib_typeU L (IndSpec_u0 SS ls))` by
    metis_tac[IndSpec_adm_mem_typeU] >>
  fs[IndSpec_NestFacts_def] >>
  `FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)) (base L)
     (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X))` by metis_tac[] >>
  `LENGTH (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) = IndSpec_nP (NestInfo_KS N)` by
    metis_tac[FitsVals_length,IndSpec_nP_def] >>
  `(NestInfo_KS N).toIndBase.indices = []` by
    fs[NestInfo_Positive_def,NestInfo_KS_def,IndBase_spec_def] >>
  `IndSpec_nI (NestInfo_KS N) = 0` by simp[IndSpec_nI_def] >>
  simp[IndSpec_classSet_def,IndSpec_famSet_def,IndSpec_famSetF_def] >>
  `IndSpec_classArgsV L SS M ls N ps (IndSpec_adm L SS ls X) =
    REVERSE (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X))` by simp[IndSpec_psK_def] >>
  simp[appList_lamCtx,shiftE_zero_zero,readEnv_consList,readEnv_def |> Q.SPEC `0`,COUNT_LIST_def]
QED

(* Lean: Fragment.IndSpec.Repl  NestSem.lean:310 *)
Definition IndSpec_Repl_def:
  (IndSpec_Repl L N Y WW' [] [] [] <=> T) /\
  (IndSpec_Repl L N Y WW' (f :: fields) (v :: vs) (v' :: vs') <=>
    IndSpec_Repl L N Y WW' fields vs vs' /\
    (if NestInfo_isMember N (LENGTH fields) f then L.Mem v' Y
     else if Field_isRec f then L.Mem v' (WW' []) else v' = v)) /\
  (IndSpec_Repl L N Y WW' fields fs fs' <=> F)
End

(* Lean: Fragment.IndSpec.Repl_length  NestSem.lean:320 *)
Theorem IndSpec_Repl_length:
  IndLib L ==>
  IndSpec_Repl L N Y WW' fields fs fs' ==> LENGTH fs = LENGTH fields /\ LENGTH fs' = LENGTH fields
Proof
  disch_tac >> qid_spec_tac `fs'` >> qid_spec_tac `fs` >>
  Induct_on `fields` >> Cases_on `fs` >> Cases_on `fs'` >>
  simp[IndSpec_Repl_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Repl_consList_eq  NestSem.lean:332 *)
Theorem IndSpec_Repl_consList_eq:
  IndLib L ==>
  IndSpec_Repl L N Y WW' fields fs fs' ==>
  !i f. oEL i fields = SOME f ==> ~NestInfo_isMember N (LENGTH fields - 1 - i) f ==>
  ~Field_isRec f ==> consList fs (base L) i = consList fs' (base L) i
Proof
  disch_tac >> qid_spec_tac `fs'` >> qid_spec_tac `fs` >>
  Induct_on `fields` >> Cases_on `fs` >> Cases_on `fs'` >>
  simp[IndSpec_Repl_def,oEL_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `i` >> gvs[oEL_def,consList_def,cons_def,SUC_SUB1,
    DECIDE ``!a i. a - SUC i = a - 1 - i``] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.FitsFields_psK_repl  NestSem.lean:357 *)
Theorem IndSpec_FitsFields_psK_repl:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !X Y WW WW' ps fields fs fs'. (!i f. oEL i fields = SOME f ==> NestInfo_FieldPos N fields i f) ==>
  IndSpec_ListNoRecDep fields ==>
  IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW (IndSpec_psK L SS M ls N ps X) fields fs ==>
  IndSpec_Repl L N Y WW' fields fs fs' ==>
  IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW' (IndSpec_psK L SS M ls N ps Y) fields fs'
Proof
  disch_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `fs'` >> qid_spec_tac `fs` >>
  Induct_on `fields` >> Cases_on `fs` >> Cases_on `fs'` >>
  simp[IndSpec_FitsFields_def,IndSpec_Repl_def] >>
  rpt strip_tac
  >- metis_tac[NestInfo_FieldPos_tail,IndSpec_ListNoRecDep_tail] >>
  rename1 `IndSpec_fieldSet _ _ _ _ _ _ ws f` >>
  rename1 `IndSpec_Repl L N Y WW' rest vs ws` >>
  `NestInfo_FieldPos N (f::rest) 0 f` by metis_tac[oEL_def] >>
  `LENGTH vs = LENGTH rest` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH ws = LENGTH rest` by metis_tac[IndSpec_Repl_length] >>
  `IndSpec_fieldNoRecDep rest f` by metis_tac[IndSpec_ListNoRecDep_head] >>
  Cases_on `f` >> gvs[NestInfo_FieldPos_def,SUC_SUB1] >>
  TRY (gvs[IndSpec_fieldSet_def,NestInfo_isMember_def,Field_isRec_def,piCtx_def,
           IndSpec_reflBody_def,IndSpec_idxVals_def] >> NO_TAC) >>
  TRY (gvs[NestInfo_isMember_self,IndSpec_fieldSet_def,IndSpec_interp_memberVar] >> NO_TAC) >>
  rename1 `Field_ordinary A` >>
  `~NestInfo_isMember N (LENGTH rest) (Field_ordinary A)` by
    metis_tac[NestInfo_isMember_eq_false_of_usesVar] >>
  fs[Field_isRec_def,IndSpec_fieldSet_def,IndSpec_fieldNoRecDep_def] >>
  qmatch_goalsub_abbrev_tac `interp L M phi (consList ws (envP L pY)) A` >>
  `interp L M phi (consList vs (envP L (IndSpec_psK L SS M ls N ps X))) A =
   interp L M phi (consList ws (envP L pY)) A` suffices_by metis_tac[] >>
  unabbrev_all_tac >> irule IndSpec_interp_psK_env_congr >>
  simp[] >> TRY (qexists_tac `LENGTH rest` >> simp[]) >>
  rpt strip_tac >>
  `?f'. oEL i rest = SOME f'` by simp[oEL_THM] >>
  `~NestInfo_isMember N (LENGTH rest - 1 - i) f'` by
    (qpat_x_assum `!j f'. oEL j (_::_) = SOME f' ==> _` (qspecl_then [`SUC i`,`f'`] mp_tac) >>
     simp[oEL_def,DECIDE ``!a i. a - SUC i = a - 1 - i``] >> fs[]) >>
  metis_tac[IndSpec_Repl_consList_eq]
QED

(* Lean: Fragment.IndSpec.fieldPos_of  NestSem.lean:426 *)
Theorem IndSpec_fieldPos_of:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !c. MEM c N.K.ctors ==>
  (!i f. oEL i c.fields = SOME f ==> NestInfo_FieldPos N c.fields i f) /\
  IndSpec_ListNoRecDep c.fields
Proof
  rpt strip_tac >> fs[IndSpec_NestFacts_def] >>
  TRY (metis_tac[NestInfo_FieldPos_of_positive]) >>
  `(NestInfo_KS N).toIndBase = N.K` by simp[NestInfo_KS_def,IndBase_spec_def] >>
  drule IndSpec_noRecDep_drop >> simp[] >>
  disch_then (drule_then (qspec_then `0` mp_tac)) >> simp[]
QED

(* Lean: Fragment.IndSpec.KS_idxVals  NestSem.lean:434 *)
Theorem IndSpec_KS_idxVals:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !c. MEM c N.K.ctors ==> !rho. IndSpec_idxVals L (NestInfo_KS N) M (IndSpec_lsK SS ls N) rho c.idx = []
Proof
  rpt strip_tac >> fs[IndSpec_NestFacts_def,NestInfo_Positive_def] >>
  `c.idx = []` by metis_tac[] >> simp[IndSpec_idxVals_def]
QED

(* Lean: Fragment.NestInfo.FieldPos_drop  NestSem.lean:441 *)
Theorem NestInfo_FieldPos_drop:
  (!i f. oEL i fields = SOME f ==> NestInfo_FieldPos N fields i f) ==>
  !i f. oEL i (DROP n fields) = SOME f ==> NestInfo_FieldPos N (DROP n fields) i f
Proof
  qid_spec_tac `fields` >> Induct_on `n` >- simp[] >>
  gen_tac >> Cases_on `fields` >- simp[oEL_def] >>
  simp[DROP] >> rpt strip_tac >>
  qpat_x_assum `!xs:Field list. _` irule >> simp[] >>
  drule NestInfo_FieldPos_tail >> simp[]
QED

(* Lean: Fragment.IndSpec.Repl_exists  NestSem.lean:451 *)
Theorem IndSpec_Repl_exists:
  IndLib L ==>
  L.Mem y Y ==> !fields fs. (!i f. oEL i fields = SOME f ==> NestInfo_FieldPos N fields i f) ==>
  IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW (IndSpec_psK L SS M ls N ps X) fields fs ==>
  ?fs'. IndSpec_Repl L N Y WW fields fs fs'
Proof
  disch_tac >> disch_tac >> Induct_on `fields` >> Cases_on `fs` >>
  simp[IndSpec_FitsFields_def,IndSpec_Repl_def] >>
  rpt strip_tac >>
  TRY (qexists_tac `[]` >> simp[IndSpec_Repl_def] >> NO_TAC) >>
  rename1 `IndSpec_FitsFields L _ M _ WW _ rest vs` >>
  rename1 `IndSpec_fieldSet _ _ _ _ _ _ _ f` >>
  `?ws. IndSpec_Repl L N Y WW rest vs ws` by metis_tac[NestInfo_FieldPos_tail] >>
  `NestInfo_FieldPos N (f::rest) 0 f` by metis_tac[oEL_def] >>
  Cases_on `f` >> gvs[NestInfo_FieldPos_def,SUC_SUB1] >>
  TRY (gvs[IndSpec_fieldSet_def,NestInfo_isMember_def,Field_isRec_def,piCtx_def,
           IndSpec_reflBody_def,IndSpec_idxVals_def] >>
       rename1 `L.Mem v (WW [])` >> qexists_tac `v::ws` >>
       simp[IndSpec_Repl_def,NestInfo_isMember_def,Field_isRec_def] >> NO_TAC) >>
  TRY (qexists_tac `y::ws` >> gvs[IndSpec_Repl_def,NestInfo_isMember_self,Field_isRec_def] >> NO_TAC) >>
  rename1 `Field_ordinary A` >>
  `~NestInfo_isMember N (LENGTH rest) (Field_ordinary A)` by
    metis_tac[NestInfo_isMember_eq_false_of_usesVar] >>
  rename1 `L.Mem v (IndSpec_fieldSet _ _ _ _ _ _ _ _)` >>
  qexists_tac `v::ws` >> simp[IndSpec_Repl_def,Field_isRec_def]
QED
