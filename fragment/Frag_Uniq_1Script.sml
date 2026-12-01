Theory Frag_Uniq_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1
Libs intLib

(* Lean: Fragment.IndSpec.Subsingleton  Uniq.lean:40 *)
Definition IndSpec_Subsingleton_def:
  IndSpec_Subsingleton (L : 'V lib) (SS : IndSpec) M ls <=>
    LENGTH SS.toIndBase.ctors <= 1 /\
    (!c. MEM c SS.toIndBase.ctors ==>
      !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
        !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
          !k. k < LENGTH c.fields ==>
            IndSpec_fieldVal L fs k = L.pt \/
            MEM (Expr_bvar (LENGTH c.fields - 1 - k)) c.idx)
End

(* Lean: Fragment.IndSpec.fieldVal_eq_getElem  Uniq.lean:52 *)
Theorem IndSpec_fieldVal_eq_getElem:
  IndLib L ==> p < LENGTH fs ==> LENGTH fs - 1 - k = p ==>
  IndSpec_fieldVal L fs k = EL p fs
Proof
  rw[IndSpec_fieldVal_def, List_getD_def, oEL_THM, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.uniq_of_subsingleton  Uniq.lean:60 *)
Theorem IndSpec_uniq_of_subsingleton:
  IndLib L ==> IndSpec_Subsingleton L SS M ls ==> IndSpec_Uniq L SS M ls
Proof
  simp[IndSpec_Uniq_def, IndSpec_Mem_def] >> rpt strip_tac >>
  qpat_x_assum `x = _` SUBST_ALL_TAC >>
  qpat_x_assum `x' = _` SUBST_ALL_TAC >>
  `LENGTH SS.toIndBase.ctors <= 1` by fs[IndSpec_Subsingleton_def] >>
  `j < LENGTH SS.toIndBase.ctors /\ j' < LENGTH SS.toIndBase.ctors` by
    fs[oEL_EQ_EL] >>
  `j = 0 /\ j' = 0` by intLib.ARITH_TAC >>
  qpat_x_assum `j = 0` SUBST_ALL_TAC >>
  qpat_x_assum `j' = 0` SUBST_ALL_TAC >>
  `c = c'` by metis_tac[SOME_11] >>
  qpat_x_assum `c = c'` SUBST_ALL_TAC >>
  `MEM c' SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
  `LENGTH fs = LENGTH c'.fields /\ LENGTH fs' = LENGTH c'.fields` by
    metis_tac[IndSpec_FitsFields_length] >>
  `!e. MEM e c'.idx ==>
    interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) e =
    interp L M (IndSpec_psi SS ls) (consList fs' (envP L ps)) e` by
    (qpat_x_assum `iss = IndSpec_idxVals _ _ _ _ (consList fs _) _` mp_tac >>
     qpat_x_assum `iss = IndSpec_idxVals _ _ _ _ (consList fs' _) _`
       (fn th => REWRITE_TAC[th]) >>
     simp[IndSpec_idxVals_def, MAP_EQ_f]) >>
  `fs = fs'` suffices_by simp[] >>
  simp[LIST_EQ_REWRITE] >> rpt strip_tac >>
  rename1 `EL p fs = EL p fs'` >>
  Cases_on `MEM (Expr_bvar p) c'.idx` >-
   (`SetLib L` by fs[IndLib_def, UnivLib_def] >>
    qpat_x_assum `!e. MEM e c'.idx ==> _`
      (qspec_then `Expr_bvar p` mp_tac) >>
    simp[interp_bvar, consList_lt]) >>
  qabbrev_tac `k = LENGTH c'.fields - 1 - p` >>
  `k < LENGTH c'.fields /\ LENGTH c'.fields - 1 - k = p` by
    (qunabbrev_tac `k` >> intLib.ARITH_TAC) >>
  `IndSpec_fieldVal L fs k = L.pt /\ IndSpec_fieldVal L fs' k = L.pt` by
    (qpat_x_assum `IndSpec_Subsingleton _ _ _ _`
       (strip_assume_tac o REWRITE_RULE[IndSpec_Subsingleton_def]) >>
     metis_tac[]) >>
  metis_tac[IndSpec_fieldVal_eq_getElem]
QED
