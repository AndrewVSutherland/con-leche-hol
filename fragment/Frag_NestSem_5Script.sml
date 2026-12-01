Theory Frag_NestSem_5
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3 Frag_NestSem_4

(* Lean: Fragment.IndSpec.jointOp_maps  NestSem.lean:698 *)
Theorem IndSpec_jointOp_maps:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X Y. InUniv L (IndSpec_u0 SS ls) X ==> InUniv L (IndSpec_u0 SS ls) Y ==>
  InUniv L (IndSpec_u0 SS ls) (IndSpec_jointOp L SS M ls N ps (\s. case s of INL x => X x | INR y => Y y))
Proof
  rpt strip_tac >> simp[IndSpec_jointOp_def] >>
  `IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_u0 SS ls`
    by fs[IndSpec_NestFacts_def] >>
  `L.Mem (X ()) (L.univv (IndSpec_u0 SS ls))` by fs[InUniv_def] >>
  `IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
      (IndSpec_psK L SS M ls N ps (X ()))`
    by metis_tac[IndSpec_NestFacts_domsBoundedK] >>
  `IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
      (IndSpec_psK L SS M ls N ps (X ()))`
    by metis_tac[IndSpec_NestFacts_contOkK] >>
  drule_all IndSpec_famOp_maps >> simp[MapsFam_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Fam_psK_acc  NestSem.lean:709 *)
Theorem IndSpec_Fam_psK_acc:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==> SS.nest = SOME N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  !v. L.Mem v (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) []) ==>
  ?B g. SetLib_Sub L B (IndSpec_classBound L SS) /\
    (!b. L.Mem b B ==> L.Mem (g b) X) /\
    (!X'. L.Mem X' (L.univv (IndSpec_u0 SS ls)) ==>
      (!b. L.Mem b B ==> L.Mem (g b) X') ==> L.Mem v (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X') []))
Proof
  rpt strip_tac >>
  `AccFam L (IndSpec_u0 SS ls) (lfpP L (IndSpec_u0 SS ls)
     (IndSpec_jointOp L SS M ls N ps)) (accPaths L (IndSpec_natsBelow L (NestInfo_maxFields N)))`
    by (irule lfpP_acc >> rpt conj_tac >>
        FIRST [(asm_rewrite_tac [] >> NO_TAC),
               metis_tac [IndSpec_natsBelow_mem_univ],
               metis_tac [IndSpec_jointOp_acc],
               metis_tac [IndSpec_jointOp_maps]]) >>
  qpat_x_assum `AccFam _ _ _ _` mp_tac >> simp[AccFam_def] >>
  disch_then (qspec_then `\u:unit. X` mp_tac) >>
  simp[InUniv_def] >> disch_then (qspecl_then [`[]`, `v`] mp_tac) >>
  `!XX. lfpP L (IndSpec_u0 SS ls) (IndSpec_jointOp L SS M ls N ps)
      (\u:unit. XX) = IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
         (IndSpec_psK L SS M ls N ps XX)` by metis_tac[IndSpec_lfpP_jointOp] >>
  simp[] >> strip_tac >> qexistsl_tac [`B`, `\b. SND (g b)`] >>
  simp[IndSpec_classBound_def] >> fs[InFam_def] >>
  rpt strip_tac >> first_x_assum (qspec_then `\u:unit. X'` mp_tac) >>
  simp[InUniv_def]
QED

(* Lean: Fragment.IndSpec.Fam_psK_mono  NestSem.lean:733 *)
Theorem IndSpec_Fam_psK_mono:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==> SS.nest = SOME N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X Y. SetLib_Sub L X Y ==>
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==>
  SetLib_Sub L (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) []) (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps Y) [])
Proof
  rw[SetLib_Sub_def] >>
  drule_all IndSpec_Fam_psK_acc >> metis_tac[]
QED

Theorem nest_repl_of_sep_fields:
  SetLib L ==> L.Mem y Y ==>
  !fields vs. (!i f. oEL i fields = SOME f ==> NestInfo_FieldPos N fields i f) ==>
  IndSpec_FitsFields L KS M ls (\is. L.sep (WW is) (\w. ?z. L.Mem z (WW' []))) ps fields vs ==>
  ?vs'. IndSpec_Repl L N Y WW' fields vs vs'
Proof
  rpt disch_tac >>
  `!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z`
    by fs[SetLib_def] >>
  Induct >- (gen_tac >> Cases_on `vs` >> simp[IndSpec_FitsFields_def, IndSpec_Repl_def, oEL_def] >>
    qexists_tac `[]` >> simp[IndSpec_Repl_def]) >>
  rpt gen_tac >> Cases_on `vs` >> simp[IndSpec_FitsFields_def, IndSpec_Repl_def] >>
  disch_tac >> strip_tac >>
  `?vs'. IndSpec_Repl L N Y WW' fields t vs'`
    by metis_tac[NestInfo_FieldPos_tail] >>
  `NestInfo_FieldPos N (h::fields) 0 h` by (first_x_assum irule >> simp[oEL_def]) >>
  Cases_on `h` >> fs[NestInfo_FieldPos_def] >-
    (qexists_tac `y::vs'` >> simp[IndSpec_Repl_def, NestInfo_isMember_self]) >-
    (qexists_tac `h'::vs'` >> simp[IndSpec_Repl_def, NestInfo_isMember_eq_false_of_usesVar, Field_isRec_def]) >>
  qpat_x_assum `L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ _)` mp_tac >>
  simp[IndSpec_fieldSet_def, piCtx_nil, IndSpec_reflBody_def, IndSpec_idxVals_def] >>
  strip_tac >>
  qexists_tac `z::vs'` >> simp[IndSpec_Repl_def, NestInfo_isMember_def, Field_isRec_def]
QED

(* Lean: Fragment.IndSpec.Fam_psK_inhab  NestSem.lean:748 *)
Theorem IndSpec_Fam_psK_inhab:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X Y y.
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==> L.Mem y Y ==>
  (?v. L.Mem v (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) [])) ==> ?v. L.Mem v (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps Y) [])
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_NoRecDep (NestInfo_KS N)` by fs[IndSpec_NestFacts_def] >>
  qabbrev_tac `px = IndSpec_psK L SS M ls N ps X` >>
  qabbrev_tac `py = IndSpec_psK L SS M ls N ps Y` >>
  `IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) px /\
   IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) py`
    by (unabbrev_all_tac >> metis_tac[IndSpec_NestFacts_domsBoundedK]) >>
  `IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N) px /\
   IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N) py`
    by metis_tac[IndSpec_NestFacts_contOkK] >>
  qabbrev_tac `WX = IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) px` >>
  qabbrev_tac `WY = IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) py` >>
  qabbrev_tac `PP = (\is w. if L.Mem w (WX is) then (?z. L.Mem z (WY [])) else (?z. L.Mem z (WY [])))` >>
  `PP [] v` suffices_by simp[Abbr `PP`] >>
  irule IndSpec_Fam_induction >>
  qexistsl_tac [`L`, `M`, `NestInfo_KS N`, `IndSpec_lsK SS ls N`, `px`] >>
  simp[] >> rpt conj_tac >> TRY (fs[Abbr `WX`] >> NO_TAC) >>
  simp[Abbr `PP`, IndSpec_Inst_def] >>
  rpt strip_tac >>
  `MEM c N.K.ctors` by
    (fs[NestInfo_KS_def, IndBase_spec_def] >> metis_tac[oEL_EQ_EL, EL_MEM]) >>
  drule_all IndSpec_fieldPos_of >> strip_tac >>
  qpat_x_assum `SetLib L` (fn hlib =>
    qpat_x_assum `L.Mem y Y` (fn hy =>
      drule_all (MATCH_MP (MATCH_MP nest_repl_of_sep_fields hlib) hy))) >>
  strip_tac >>
  `IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WY py c.fields vs'`
    by (qunabbrev_tac `px` >> qunabbrev_tac `py` >> metis_tac[IndSpec_FitsFields_psK_repl]) >>
  qexists_tac `IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS ls N) j vs'` >>
  fs[Abbr `WY`] >> drule_all IndSpec_ctorVal_mem_Fam >>
  `!rho. IndSpec_idxVals L (NestInfo_KS N) M (IndSpec_lsK SS ls N) rho c.idx = []`
    by metis_tac[IndSpec_KS_idxVals] >> simp[]
QED

(* Lean: Fragment.IndSpec.contClause_of  NestSem.lean:814 *)
Theorem IndSpec_contClause_of:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==> SS.nest = SOME N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> IndSpec_ContClause L SS M ls N ps
Proof
  rpt strip_tac >>
  `IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_u0 SS ls`
    by fs[IndSpec_NestFacts_def] >>
  `!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    IndSpec_classSet L SS M ls N ps X =
    IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
      (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) []`
    by metis_tac[IndSpec_classSet_eq_Fam] >>
  rw[IndSpec_ContClause_def] >-
    metis_tac[IndSpec_Fam_mem_univ] >-
    (`L.Mem (IndSpec_adm L SS ls X) (L.univv (IndSpec_u0 SS ls))`
       by metis_tac[IndSpec_adm_mem_univ] >>
     drule_all IndSpec_Fam_psK_acc >> strip_tac >>
     qexistsl_tac [`B`, `g`] >> simp[] >> conj_tac >-
       metis_tac[IndSpec_adm_sub, SetLib_Sub_def] >>
     metis_tac[IndSpec_adm_mem_univ, IndSpec_mem_adm_of]) >>
  metis_tac[IndSpec_Fam_psK_inhab, IndSpec_adm_mem_univ]
QED

(* Lean: Fragment.IndSpec.contOk_of  NestSem.lean:840 *)
Theorem IndSpec_contOk_of:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==> SS.nest = SOME N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> IndSpec_ContOk L SS M ls ps
Proof
  rw[IndSpec_ContOk_def] >> metis_tac[IndSpec_contClause_of]
QED
