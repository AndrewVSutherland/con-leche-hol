Theory Frag_IndSem_6
Libs intLib
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5

Theorem famOp_image_intro[local]:
  UnivLib L ==> L.Mem a A ==> L.Mem (f a) (L.image f A)
Proof
  rw[UnivLib_def] >> metis_tac[]
QED

Theorem famOp_union_intro[local]:
  IndLib L ==> (?k. k < n /\ L.Mem b (ff k)) ==>
    L.Mem b (listUnion L (MAP ff (COUNT_LIST n)))
Proof
  rpt strip_tac >>
  simp[mem_listUnion] >> qexists_tac `ff k` >>
  simp[MEM_MAP, MEM_COUNT_LIST] >> metis_tac[]
QED

Theorem famOp_container_get[local]:
  IndLib L ==> IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container ==> k < LENGTH c.fields ==>
  ?N. SS.nest = SOME N /\
      L.Mem (IndSpec_fieldVal L fs k)
        (IndSpec_classSet L SS M ls N ps (WW (IndSpec_memberIdx L SS M ls N ps)))
Proof
  rpt strip_tac >>
  drule_then drule IndSpec_FitsFields_get >>
  disch_then (qspecl_then [`k`,`Field_container`] mp_tac) >>
  Cases_on `SS.nest` >>
  gvs[IndSpec_fieldSet_container, IndSpec_fieldSet_container_none]
  >- metis_tac[IndLib_def, UnivLib_not_mem_empty] >>
  drule_then drule IndSpec_fieldSet_container >> simp[]
QED

Theorem famOp_container_choice[local]:
  IndLib L ==> IndSpec_ContOk L SS M ls ps ==> InUniv L (IndSpec_u0 SS ls) WW ==>
  IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  ?Bk gk. !k N. SS.nest = SOME N ==>
    oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container ==> k < LENGTH c.fields ==>
    SetLib_Sub L (Bk k) (IndSpec_classBound L SS) /\
    (!b. L.Mem b (Bk k) ==> L.Mem (gk k b) (WW (IndSpec_memberIdx L SS M ls N ps))) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
      (!b. L.Mem b (Bk k) ==> L.Mem (gk k b) X) ==>
      L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classSet L SS M ls N ps X))
Proof
  rpt strip_tac >>
  qabbrev_tac `QQ = \k B g. !N. SS.nest = SOME N ==>
    oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container ==> k < LENGTH c.fields ==>
    SetLib_Sub L B (IndSpec_classBound L SS) /\
    (!b. L.Mem b B ==> L.Mem (g b) (WW (IndSpec_memberIdx L SS M ls N ps))) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
      (!b. L.Mem b B ==> L.Mem (g b) X) ==>
      L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classSet L SS M ls N ps X))` >>
  `!k. ?B g. QQ k B g` by (
    simp[Abbr`QQ`] >> gen_tac >>
    Cases_on `oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container /\ k < LENGTH c.fields` >>
    fs[] >>
    drule_then drule famOp_container_get >>
    disch_then (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
    `IndSpec_ContClause L SS M ls N ps` by fs[IndSpec_ContOk_def] >>
    `L.Mem (WW (IndSpec_memberIdx L SS M ls N ps)) (L.univv (IndSpec_u0 SS ls))` by fs[InUniv_def] >>
    qpat_x_assum `IndSpec_ContClause L SS M ls N ps` (strip_assume_tac o REWRITE_RULE [IndSpec_ContClause_def]) >>
    qpat_x_assum `!X. _ ==> !v. _ ==> ?B g. _`
      (qspec_then `WW (IndSpec_memberIdx L SS M ls N ps)` mp_tac) >>
    simp[] >> metis_tac[]) >>
  drule IndSpec_skolem_pos >> simp[Abbr`QQ`]
QED

Theorem famOp_ctor_bound_intro[local]:
  IndLib L ==> oEL j SS.toIndBase.ctors = SOME c ==>
  L.Mem b (IndSpec_ctorBound L SS M ls ps c) ==> L.Mem b (IndSpec_bound L SS M ls ps)
Proof
  rpt strip_tac >>
  simp[IndSpec_bound_def, mem_listUnion, MEM_MAP, MEM_COUNT_LIST] >>
  qexists_tac `IndSpec_ctorBound L SS M ls ps c` >> simp[] >>
  qexists_tac `j` >> simp[IndSpec_n_def, List_getD_def, Option_getD_def] >>
  fs[oEL_EQ_EL]
QED

Theorem famOp_refl_bound[local]:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_ContOk L SS M ls ps ==>
  InUniv L (IndSpec_u0 SS ls) WW ==> MEM c SS.toIndBase.ctors ==>
  IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es) ==>
  k < LENGTH c.fields ==>
  FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==>
  L.Mem (pcons L (L.nat k) (L.tuple ys)) (IndSpec_ctorBound L SS M ls ps c)
Proof
  rpt strip_tac >>
  `UnivLib L` by metis_tac[IndLib_def] >>
  simp[IndSpec_ctorBound_def] >> irule famOp_union_intro >> simp[] >>
  qexists_tac `k` >> fs[] >>
  `IndSpec_ListNoRecDep (DROP (LENGTH c.fields - k) c.fields)` by metis_tac[IndSpec_noRecDep_drop] >>
  `IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) (IndSpec_earlier fs k)` by
    metis_tac[IndSpec_FitsFields_earlier, LESS_IMP_LESS_OR_EQ] >>
  `IndSpec_fieldNoRecDep (DROP (LENGTH c.fields - k) c.fields) (Field_reflexive tele es)` by (
    `LENGTH c.fields - (k + 1) + 1 = LENGTH c.fields - k` by intLib.ARITH_TAC >>
    metis_tac[IndSpec_NoRecDep_def]) >>
  qabbrev_tac `vs = IndSpec_toFam L SS M ls (IndSpec_oneSet L SS ls) (IndSpec_oneVal L SS ls) ps (DROP (LENGTH c.fields - k) c.fields) (IndSpec_earlier fs k)` >>
  simp[UnivLib_mem_famUnion] >> qexists_tac `L.tuple vs` >>
  conj_tac >- (
    simp[IndSpec_mem_fitsSet] >> qexists_tac `vs` >> simp[Abbr`vs`, IndSpec_oneFam_def] >>
    irule IndSpec_FitsFields_toFam >> simp[IndSpec_oneSet_mem_univ, IndSpec_oneVal_mem_adm, IndSpec_oneSet_zero] >> qexists_tac `WW` >>
    simp[IndSpec_oneSet_mem_univ, IndSpec_oneVal_mem_adm, IndSpec_oneSet_zero]) >>
  simp[untuple_tuple] >> irule famOp_image_intro >> simp[] >>
  `ctxSet L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele =
   ctxSet L M (IndSpec_psi SS ls) (consList vs (envP L ps)) tele` by (
    simp[Abbr`vs`] >> metis_tac[IndSpec_ctxSet_toFam]) >>
  qpat_x_assum `ctxSet _ _ _ _ _ = ctxSet _ _ _ _ _`
    (SUBST1_TAC o SYM) >> simp[mem_ctxSet] >> qexists_tac `ys` >> simp[]
QED

Theorem famOp_refl_mem[local]:
  IndLib L ==> IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es) ==>
  k < LENGTH c.fields ==>
  FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==>
  L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
    (WW (IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[IndLib_def, UnivLib_def] >>
  drule_then drule IndSpec_FitsFields_get >>
  disch_then (qspecl_then [`k`,`Field_reflexive tele es`] mp_tac) >>
  simp[IndSpec_fieldSet_def] >> strip_tac >>
  qspecl_then [`M`, `IndSpec_psi SS ls`, `consList (IndSpec_earlier fs k) (envP L ps)`, `tele`,
    `\rho. IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls rho es))`,
    `IndSpec_fieldVal L fs k`, `ys`] mp_tac (UNDISCH appList_mem_of_piCtx) >>
  simp[] >> metis_tac[IndSpec_reflBody_sub, SetLib_Sub_def]
QED

(* Lean: Fragment.IndSpec.famOp_acc  IndSem.lean:1303 *)
Theorem IndSpec_famOp_acc:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_ContOk L SS M ls ps ==> AccFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) (IndSpec_bound L SS M ls ps)
Proof
  rpt strip_tac >> simp[AccFam_def, IndSpec_mem_famOp, IndSpec_Inst_def] >>
  rpt strip_tac >>
  `UnivLib L` by metis_tac[IndLib_def] >>
  `MEM c SS.toIndBase.ctors` by fs[oEL_EQ_EL, EL_MEM] >>
  drule_then drule famOp_container_choice >>
  disch_then drule >> disch_then drule >> strip_tac >>
  qexistsl_tac [`IndSpec_instSupp L SS M ls ps c fs Bk`, `IndSpec_instOcc L SS M ls ps c fs gk`] >>
  conj_tac >- (
    simp[SetLib_Sub_def, IndSpec_mem_instSupp'] >> rpt strip_tac >> gvs[] >>
    drule_then drule famOp_ctor_bound_intro >> disch_then irule
    >- (irule famOp_refl_bound >> simp[] >> metis_tac[]) >>
    simp[IndSpec_ctorBound_def] >> irule famOp_union_intro >> simp[] >> qexists_tac `k` >> fs[] >>
    irule famOp_image_intro >> simp[] >>
    `?N. SS.nest = SOME N` by (
      drule_then drule famOp_container_get >>
      disch_then (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]) >>
    first_x_assum (qspecl_then [`k`, `N`] mp_tac) >> simp[SetLib_Sub_def]) >>
  conj_tac >- (
    simp[IndSpec_mem_instSupp', InFam_def] >> rpt strip_tac >> gvs[]
    >- (`oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es)` by simp[] >>
        drule_then drule IndSpec_instOcc_code >>
        disch_then (fn th => simp[th]) >>
        irule famOp_refl_mem >> simp[] >> metis_tac[]) >>
    `?N. SS.nest = SOME N` by (
      drule_then drule famOp_container_get >>
      disch_then (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]) >>
    `oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container` by simp[] >>
    drule_then drule IndSpec_instOcc_code_cont >>
    disch_then drule >> disch_then (fn th => simp[th]) >>
    first_x_assum (qspecl_then [`k`, `N`] mp_tac) >> simp[]) >>
  rpt strip_tac >> qexistsl_tac [`j'`, `c`, `fs`] >> simp[] >>
  irule IndSpec_FitsFields_retype >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `L.Mem (pcons L (L.nat k) (L.tuple ys)) (IndSpec_instSupp L SS M ls ps c fs Bk)` by
        (simp[IndSpec_mem_instSupp'] >> metis_tac[]) >>
      `oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es)` by simp[] >>
      drule_then drule IndSpec_instOcc_code >>
      disch_then (fn th =>
        qpat_x_assum `!a. L.Mem a (IndSpec_instSupp L SS M ls ps c fs Bk) ==> _`
          (qspec_then `pcons L (L.nat k) (L.tuple ys)` mp_tac) >>
        simp[InFam_def, th])) >>
  conj_tac >- (
    rpt strip_tac >>
    first_x_assum (qspecl_then [`k`, `N`] mp_tac) >> simp[] >> strip_tac >>
    first_x_assum irule >> fs[InUniv_def] >>
    rpt strip_tac >>
    `L.Mem (pcons L (L.nat k) b) (IndSpec_instSupp L SS M ls ps c fs Bk)` by
      (simp[IndSpec_mem_instSupp'] >> metis_tac[]) >>
    `oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container` by simp[] >>
    drule_then drule IndSpec_instOcc_code_cont >> disch_then drule >>
    disch_then (fn th =>
      qpat_x_assum `!a. L.Mem a (IndSpec_instSupp L SS M ls ps c fs Bk) ==> _`
        (qspec_then `pcons L (L.nat k) b` mp_tac) >>
      simp[InFam_def, th])) >>
  qexists_tac `WW` >> simp[]
QED
