Theory Frag_IndSem_5
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4

Theorem retype_oEL_tail[local]:
  k < LENGTH xs ==>
  oEL (LENGTH (x::xs) - 1 - k) (x::xs) = oEL (LENGTH xs - 1 - k) xs
Proof
  strip_tac >>
  `LENGTH (x::xs) - 1 - k = SUC (LENGTH xs - 1 - k)` by
    (simp[] >> numLib.ARITH_TAC) >>
  simp[oEL_def]
QED

Theorem retype_refl_field[local]:
  IndLib L ==> SetLib L ==>
  InUniv L (IndSpec_u0 SS ls) WW ==> InUniv L (IndSpec_u0 SS ls) WW' ==>
  L.Mem v (IndSpec_fieldSet L SS M ls WW ps fs (Field_reflexive tele es)) ==>
  (!ys. FitsVals L M (IndSpec_psi SS ls) (consList fs (envP L ps)) tele ys ==>
    L.Mem (appList L v (REVERSE ys))
      (WW' (IndSpec_idxVals L SS M ls (consList ys (consList fs (envP L ps))) es))) ==>
  L.Mem v (IndSpec_fieldSet L SS M ls WW' ps fs (Field_reflexive tele es))
Proof
  rw[IndSpec_fieldSet_def] >>
  irule piCtx_retype >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> irule IndSpec_mem_reflBody_of >> simp[] >>
      qexists_tac `WW (IndSpec_idxVals L SS M ls (consList ys (consList fs (envP L ps))) es)` >>
      drule_then (qspecl_then [`M`, `IndSpec_psi SS ls`, `consList fs (envP L ps)`, `tele`,
        `\rho'. IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls rho' es))`,
        `v`, `ys`] mp_tac) appList_mem_of_piCtx >> simp[])
  >- (rpt strip_tac >> irule IndSpec_IsTy_reflBody >> simp[] >>
      metis_tac[IndSpec_fibre_mem_univ_zero])
  >- (qexists_tac `\rho'. IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls rho' es))` >>
      simp[] >> rpt strip_tac >> irule IndSpec_IsTy_reflBody >> simp[] >>
      metis_tac[IndSpec_fibre_mem_univ_zero])
QED

(* Lean: Fragment.IndSpec.FitsFields_retype  IndSem.lean:1237 *)
Theorem IndSpec_FitsFields_retype:
  IndLib L ==> IndSpec_ContOk L SS M ls ps ==> !WW WW'. InUniv L (IndSpec_u0 SS ls) WW ==> InUniv L (IndSpec_u0 SS ls) WW' ==> !fields fs. IndSpec_FitsFields L SS M ls WW ps fields fs ==>
    (!k tele es. oEL (LENGTH fields - 1 - k) fields = SOME (Field_reflexive tele es) ==> k < LENGTH fields ==>
      !ys. FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==> L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys)) (WW' (IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es))) ==>
    (!k. oEL (LENGTH fields - 1 - k) fields = SOME Field_container ==> k < LENGTH fields ==> !N. SS.nest = SOME N ==>
      L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classSet L SS M ls N ps (WW' (IndSpec_memberIdx L SS M ls N ps)))) ==>
    IndSpec_FitsFields L SS M ls WW' ps fields fs
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  disch_tac >> disch_tac >>
  `UnivLib L` by fs[IndLib_def] >> `SetLib L` by fs[UnivLib_def] >>
  Induct_on `fields`
  >- (Cases_on `fs` >> simp[IndSpec_FitsFields_def]) >>
  rpt gen_tac >> rename1 `f::fields` >> Cases_on `fs`
  >- simp[IndSpec_FitsFields_def] >>
  rename1 `IndSpec_FitsFields L SS M ls WW' ps (f::fields) (v::fs)` >> PURE_REWRITE_TAC[IndSpec_FitsFields_def] >>
  strip_tac >> disch_tac >> disch_tac >>
  `LENGTH fs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  conj_tac
  >- (first_x_assum irule >> simp[] >> conj_tac
      >- (rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> strip_tac >>
          qpat_x_assum `!k tele es. oEL _ (f::fields) = _ ==> _` (qspecl_then [`k`,`tele`,`es`] mp_tac) >>
          `k < LENGTH (f::fields)` by simp[] >>
          `k < LENGTH fs /\ k <= LENGTH fs` by simp[LESS_IMP_LESS_OR_EQ] >>
          simp[retype_oEL_tail, IndSpec_fieldVal_cons, IndSpec_earlier_cons])
      >- (rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> strip_tac >>
          qpat_x_assum `!k. oEL _ (f::fields) = SOME Field_container ==> _` (qspec_then `k` mp_tac) >>
          `k < LENGTH (f::fields)` by simp[] >>
          `k < LENGTH fs` by simp[] >>
          simp[retype_oEL_tail, IndSpec_fieldVal_cons])) >>
  `IndSpec_fieldVal L (v::fs) (LENGTH fields) = v` by
    simp[IndSpec_fieldVal_def, List_getD_def, Option_getD_def, oEL_def] >>
  `IndSpec_earlier (v::fs) (LENGTH fields) = fs` by
    simp[IndSpec_earlier_def, DROP_def] >>
  Cases_on `f`
  >- fs[IndSpec_fieldSet_def]
  >- (rename1 `L.Mem v (IndSpec_fieldSet L SS M ls WW' ps fs (Field_reflexive tele es))` >>
      irule retype_refl_field >> simp[] >> conj_tac
      >- (qpat_x_assum `!k tele es. oEL _ (_::fields) = _ ==> _`
            (qspecl_then [`LENGTH fields`,`tele`,`es`] mp_tac) >> simp[oEL_def])
      >- (qexists_tac `WW` >> simp[]))
  >- (Cases_on `SS.nest`
      >- (fs[IndSpec_fieldSet_def] >> metis_tac[UnivLib_not_mem_empty]) >>
      rename1 `SS.nest = SOME N` >> simp[IndSpec_fieldSet_def] >>
      qpat_x_assum `!k. oEL _ (_::fields) = SOME Field_container ==> _`
        (qspec_then `LENGTH fields` mp_tac) >> simp[oEL_def])
QED

(* Lean: Fragment.IndSpec.skolem_pos  IndSem.lean:1296 *)
Theorem IndSpec_skolem_pos:
  (!(k : num). ?(B : 'V) (g : 'V -> 'V). QQ k B g) ==> ?Bk gk. !k. QQ k (Bk k) (gk k)
Proof
  disch_tac >>
  qexists_tac `\k. @B. ?g. QQ k B g` >>
  qexists_tac `\k. @g. QQ k (@B. ?g'. QQ k B g') g` >>
  gen_tac >> BETA_TAC >>
  first_x_assum (qspec_then `k` (ACCEPT_TAC o SELECT_RULE o SELECT_RULE))
QED
