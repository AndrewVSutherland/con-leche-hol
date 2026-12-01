Theory Frag_NestRec_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestRec_1 Frag_NestRec_2

Theorem nestrec3_map_rel:
  (!x. MEM x xs ==> R x (f x)) ==> ListRel R xs (MAP f xs)
Proof
  Induct_on `xs` >> simp[ListRel_def]
QED

Theorem nestrec3_sub_index:
  n - 1 - k = n - (k + 1)
Proof
  metis_tac[SUB_PLUS,ADD_COMM]
QED

Theorem nestrec3_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def,UnivLib_def]
QED

Theorem nestrec3_mem_sep:
  SetLib L ==> (L.Mem x (L.sep A P) <=> L.Mem x A /\ P x)
Proof
  simp[SetLib_def]
QED

Theorem nestrec3_sep_mem_univ:
  SetLib L ==> L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)
Proof
  simp[SetLib_def]
QED

(* Lean: Fragment.IndSpec.IhOkN_ihSemN  NestRec.lean:639 *)
Theorem IndSpec_IhOkN_ihSemN:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex. !c fs.
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
    ListRel (IndSpec_IhOkN L SS M ls (IndSpec_RecGraphN L SS M ls N) ps ex fs) (CtorSpec_recFields c) (MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestrec3_setlib] >>
  `(!iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==>
      ?v. IndSpec_RecGraphN L SS M ls N ps ex (F,iss) x v) /\
   (!x. L.Mem x (IndSpec_classAt L SS M ls N ps) ==>
      ?v. IndSpec_RecGraphN L SS M ls N ps ex (T,[]) x v)`
    by metis_tac[IndSpec_RecGraphN_total] >>
  irule nestrec3_map_rel >> Cases_on `x` >> rpt strip_tac >>
  drule mem_recFields >> simp[] >> strip_tac >>
  drule IndSpec_FitsFields_get >> disch_then drule >>
  disch_then (qspecl_then [`q`,`r`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `r` >> fs[Field_isRec_def] >-
   (fs[IndSpec_fieldSet_def] >> simp[IndSpec_IhOkN_def,IndSpec_ihSemN_def] >>
    qexists_tac `\rho'. IndSpec_recSemN L SS M ls N ps ex
      (IndSpec_idxVals L SS M ls rho' l0)
      (appList L (IndSpec_fieldVal L fs q) (REVERSE (readEnv (LENGTH l) rho')))` >>
    simp[] >> rpt strip_tac >>
    `LENGTH ys = LENGTH l` by metis_tac[FitsVals_length] >>
    simp[readEnv_consList,IndSpec_recSemN_def] >>
    irule IndSpec_RecGraphN_recFnN >> simp[] >> first_x_assum irule >>
    `L.Mem (appList L (IndSpec_fieldVal L fs q) (REVERSE ys))
       (IndSpec_reflBody L SS ls l (IndSpec_Fam L SS M ls ps
         (IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs q) (envP L ps))) l0)))`
    by (drule appList_mem_of_piCtx >> disch_then drule >> simp[]) >>
    metis_tac[IndSpec_reflBody_sub,SetLib_Sub_def]) >>
  fs[IndSpec_fieldSet_def,IndSpec_IhOkN_def,IndSpec_ihSemN_def,
     IndSpec_rec1Sem_def,IndSpec_classAt_def] >>
  irule IndSpec_RecGraphN_recFnN >> simp[] >> first_x_assum irule >> gvs[IndSpec_classAt_def]
QED

(* Lean: Fragment.IndSpec.IhOkN_ihSemN_class  NestRec.lean:670 *)
Theorem IndSpec_IhOkN_ihSemN_class:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex. !c fs.
    IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) (\y. T) ps (IndSpec_classCtor SS N c).fields fs ==>
    ListRel (IndSpec_IhOkN L SS M ls (IndSpec_RecGraphN L SS M ls N) ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) (MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))
Proof
  rpt strip_tac >>
  irule (IndSpec_IhOkN_ihSemN_class_of |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |> DISCH_ALL) >> simp[] >>
  qexistsl_tac [`\y. T`,`IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)`] >>
  simp[] >> rpt strip_tac >> metis_tac[IndSpec_RecGraphN_total,IndSpec_classAt_def]
QED

(* Lean: Fragment.IndSpec.recSemN_eq  NestRec.lean:683 *)
Theorem IndSpec_recSemN_eq:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex. !j c.
    oEL j SS.toIndBase.ctors = SOME c ==> !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>

    IndSpec_recSemN L SS M ls N ps ex (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx)
      (IndSpec_ctorVal L SS ls j fs) =
    appList L (IndSpec_minorAt L SS ex.mins j)
      (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c))
Proof
  rpt strip_tac >> simp[IndSpec_recSemN_def,IndSpec_ctorVal_def] >>
  irule IndSpec_recFnN_eq >> simp[] >> irule IndSpec_RecGraphN_intro >>
  simp[IndSpec_rstepN_def] >>
  qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSemN L SS M ls N ps ex fs)
    (CtorSpec_recFields c)`] >>
  simp[] >> metis_tac[IndSpec_IhOkN_ihSemN]
QED

(* Lean: Fragment.IndSpec.rec1Sem_eq  NestRec.lean:699 *)
Theorem IndSpec_rec1Sem_eq:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex. !j c.
    oEL j N.K.ctors = SOME c ==> !fs. IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) (\y. T) ps (IndSpec_classCtor SS N c).fields fs ==>

    IndSpec_rec1Sem L SS M ls N ps ex (L.tag j (L.tuple (REVERSE fs))) =
    appList L (IndSpec_minorKAt L N ex.minsK j)
      (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))
Proof
  rpt strip_tac >> simp[IndSpec_rec1Sem_def] >>
  irule IndSpec_recFnN_eq >> simp[] >> irule IndSpec_RecGraphN_intro >>
  simp[IndSpec_rstepN_def] >>
  qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSemN L SS M ls N ps ex fs)
    (CtorSpec_recFields (IndSpec_classCtor SS N c))`] >>
  simp[] >> metis_tac[IndSpec_IhOkN_ihSemN_class]
QED

(* Lean: Fragment.IndSpec.IhTypedN_ihSemN_class_of  NestRec.lean:718 *)
Theorem IndSpec_IhTypedN_ihSemN_class_of:
  IndLib L ==>
  (!x. L.Mem x X ==>
    L.Mem (IndSpec_recFnN L SS M ls N ps ex (F,IndSpec_memberIdx L SS M ls N ps) x) (appList L ex.m (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [x]))) ==>

  (!y. L.Mem y (IndSpec_classSet L SS M ls N ps X) ==> Q y ==>
    L.Mem (IndSpec_rec1Sem L SS M ls N ps ex y) (appList L ex.m1 [y])) ==>
  !c fs. IndSpec_ClassFits L SS M ls N X Q ps (IndSpec_classCtor SS N c).fields fs ==>
    ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) (MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestrec3_setlib] >>
  irule nestrec3_map_rel >> Cases_on `x` >> rpt strip_tac >>
  drule mem_recFields >> simp[] >> strip_tac >>
  drule IndSpec_ClassFits_get >> disch_then drule >>
  disch_then (qspecl_then [`q`,`r`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `r` >> fs[Field_isRec_def] >-
   (drule (REWRITE_RULE [nestrec3_sub_index] IndSpec_classCtor_fields_get) >> simp[] >> strip_tac >>
    `l = [] /\ l0 = MAP (\x. Expr_liftN q x 0) N.idx`
       by metis_tac[IndSpec_classField_reflexive] >>
    qpat_x_assum `Field_reflexive _ _ = IndSpec_classField _ _ _ _` (SUBST_ALL_TAC o SYM) >>
    `q <= LENGTH fs` by metis_tac[IndSpec_ClassFits_length,LESS_IMP_LESS_OR_EQ] >>
    gvs[IndSpec_classFieldSet_def,IndSpec_IhTypedN_def,IndSpec_ihSemN_def,IndSpec_recSemN_def,piCtx_def,lamCtx_def,
         readEnv_def,COUNT_LIST_def,appList_def,IndSpec_memberIdx_earlier] >>
    first_x_assum irule >> drule IndSpec_adm_sub >> disch_then (qspecl_then [`SS`,`ls`,`X`] mp_tac) >> simp[SetLib_Sub_def] >> disch_then irule >> simp[]) >>
  gvs[IndSpec_classFieldSet_def,IndSpec_IhTypedN_def,IndSpec_ihSemN_def,nestrec3_mem_sep] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.class_mem_of  NestRec.lean:756 *)
Theorem IndSpec_class_mem_of:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex.
    (!j c. oEL j N.K.ctors = SOME c ==> IndSpec_MinorOkK L SS M ls N ps ex j c) ==>
    !X.
      L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) ==>
      (!x. L.Mem x X ==>
    L.Mem (IndSpec_recFnN L SS M ls N ps ex (F,IndSpec_memberIdx L SS M ls N ps) x) (appList L ex.m (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [x]))) ==>

      !x. L.Mem x (IndSpec_classSet L SS M ls N ps X) ==>
        L.Mem (IndSpec_rec1Sem L SS M ls N ps ex x) (appList L ex.m1 [x])
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `IndSpec_ClassLaws L SS M ls N ps` (fn th =>
    assume_tac th >> mp_tac (REWRITE_RULE [IndSpec_ClassLaws_def] th)) >>
  strip_tac >>
  qpat_x_assum `!X. _ ==> IndSpec_ClassInd L SS M ls N ps X` (qspec_then `X` mp_tac) >> simp[IndSpec_ClassInd_def] >>
  disch_then (qspec_then `\y. L.Mem (IndSpec_rec1Sem L SS M ls N ps ex y) (appList L ex.m1 [y])` mp_tac) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_then (fn th => qspec_then `x` (irule o DISCH (#1 (dest_imp (concl th)))) (UNDISCH th)) >>
  simp[] >> rpt strip_tac >>
  `L.Mem (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) (L.univv (IndSpec_u0 SS ls))`
    by simp[IndSpec_Fam_mem_univ] >>
  `IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
     (\y. T) ps (IndSpec_classCtor SS N c).fields fs`
    by (drule_all IndSpec_ClassFits_mono >> simp[]) >>
  `IndSpec_rec1Sem L SS M ls N ps ex (L.tag j (L.tuple (REVERSE fs))) =
    appList L (IndSpec_minorKAt L N ex.minsK j)
      (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)))`
    by metis_tac[IndSpec_rec1Sem_eq] >> asm_rewrite_tac[] >>
  qpat_x_assum `!j c. _ ==> IndSpec_MinorOkK L SS M ls N ps ex j c`
    (qspecl_then [`j`,`c`] mp_tac) >> simp[IndSpec_MinorOkK_def] >>
  disch_then (qspec_then `fs` mp_tac) >> simp[] >> disch_then irule >>
  irule (IndSpec_IhTypedN_ihSemN_class_of |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |> DISCH_ALL) >>
  simp[] >> qexistsl_tac [`\y. L.Mem y (IndSpec_classSet L SS M ls N ps X) /\
    L.Mem (IndSpec_rec1Sem L SS M ls N ps ex y) (appList L ex.m1 [y])`, `X`] >> simp[]
QED

(* Lean: Fragment.IndSpec.recSemN_mem  NestRec.lean:774 *)
Theorem IndSpec_recSemN_mem:
  IndLib L ==>
  SS.nest = SOME N ==> ~IndSpec_z SS ls ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex.
    (!j c. oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_MinorOkN L SS M ls ps ex j c) ==>
    (!j c. oEL j N.K.ctors = SOME c ==> IndSpec_MinorOkK L SS M ls N ps ex j c) ==>
    (!iss tt. L.Mem tt (IndSpec_Fam L SS M ls ps iss) ==>
      SetLib_IsTy L (appList L ex.m (REVERSE iss ++ [tt]))) ==>
    (!iss tt. L.Mem tt (IndSpec_Fam L SS M ls ps iss) ==>
      L.Mem (IndSpec_recSemN L SS M ls N ps ex iss tt) (appList L ex.m (REVERSE iss ++ [tt]))) /\
    (!tt. L.Mem tt (IndSpec_classAt L SS M ls N ps) ==>
      L.Mem (IndSpec_rec1Sem L SS M ls N ps ex tt) (appList L ex.m1 [tt]))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by metis_tac[nestrec3_setlib] >>
  qabbrev_tac `PP = \iss tt. L.Mem (IndSpec_recSemN L SS M ls N ps ex iss tt)
      (appList L ex.m (REVERSE iss ++ [tt]))` >>
  `!iss tt. L.Mem tt (IndSpec_Fam L SS M ls ps iss) ==> PP iss tt` by
   (drule IndSpec_Fam_induction >> disch_then drule >> disch_then drule >>
    disch_then drule >> disch_then (qspec_then `PP` (fn th => rpt strip_tac >> irule th >> simp[])) >>
    qx_genl_tac [`is0`,`t0`] >> simp[IndSpec_Inst_def] >>
    disch_then (qx_choosel_then [`j`,`c`,`fs`] strip_assume_tac) >>
    qpat_x_assum `is0 = _` SUBST_ALL_TAC >> qpat_x_assum `t0 = _` SUBST_ALL_TAC >>
    `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs`
      by metis_tac[IndSpec_FitsFields_of_sep] >>
    simp[Abbr`PP`] >>
    `IndSpec_recSemN L SS M ls N ps ex (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx)
      (IndSpec_ctorVal L SS ls j fs) = appList L (IndSpec_minorAt L SS ex.mins j)
       (REVERSE fs ++ MAP (IndSpec_ihSemN L SS M ls N ps ex fs) (CtorSpec_recFields c))`
      by metis_tac[IndSpec_recSemN_eq] >> asm_rewrite_tac[] >>
    qpat_x_assum `!j c. _ ==> IndSpec_MinorOkN L SS M ls ps ex j c`
      (qspecl_then [`j`,`c`] mp_tac) >> simp[IndSpec_MinorOkN_def] >>
    disch_then (qspec_then `fs` mp_tac) >> simp[] >> disch_then irule >>
    irule nestrec3_map_rel >> Cases_on `x` >> rpt strip_tac >>
    drule mem_recFields >> simp[] >> strip_tac >>
    drule_all (REWRITE_RULE [nestrec3_sub_index] IndSpec_sep_fields) >> strip_tac >> Cases_on `r` >> fs[Field_isRec_def] >-
      (simp[IndSpec_IhTypedN_def,IndSpec_ihSemN_def] >> irule lamCtx_mem_piCtx >> simp[] >>
       conj_tac >> rpt strip_tac >>
       drule_all FitsVals_length >> strip_tac >> simp[readEnv_consList] >> metis_tac[]) >>
    simp[IndSpec_IhTypedN_def,IndSpec_ihSemN_def] >>
    irule (IndSpec_class_mem_of |> SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |>
      SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |>
      UNDISCH |> SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |> DISCH_ALL) >>
    simp[] >> qexists_tac `L.sep (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
      (\tt. L.Mem (IndSpec_recSemN L SS M ls N ps ex (IndSpec_memberIdx L SS M ls N ps) tt)
         (appList L ex.m (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [tt])))` >>
    asm_simp_tac bool_ss [nestrec3_sep_mem_univ,IndSpec_Fam_mem_univ,SetLib_sep_sub,nestrec3_mem_sep] >>
    fs[IndSpec_recSemN_def]) >>
  conj_tac >- fs[Abbr`PP`] >>
  simp[IndSpec_classAt_def] >> rpt strip_tac >>
  irule (IndSpec_class_mem_of |> SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |>
    SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |>
    UNDISCH |> SPEC_ALL |> UNDISCH |> UNDISCH |> UNDISCH |> SPEC_ALL |> DISCH_ALL) >>
  simp[] >> qexists_tac `IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` >>
  asm_simp_tac bool_ss [IndSpec_Fam_mem_univ,SetLib_Sub_refl] >>
  fs[Abbr`PP`,IndSpec_recSemN_def]
QED
