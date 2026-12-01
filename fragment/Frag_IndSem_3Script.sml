Theory Frag_IndSem_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2

Theorem IS3_univ:
  IndLib L ==> UnivLib L
Proof
  simp[IndLib_def]
QED

Theorem IS3_set:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem IS3_tag:
  IndLib L ==> (!i x. L.tag i x <> L.pt /\ ~L.Mem (L.tag i x) L.pt) /\
    (!n i x. n <> 0 ==> L.Mem x (L.univv n) ==> L.Mem (L.tag i x) (L.univv n))
Proof
  simp[IndLib_def]
QED

Theorem IS3_tuple:
  IndLib L ==> n <> 0 ==> (!x. MEM x xs ==> L.Mem x (L.univv n)) ==>
    L.Mem (L.tuple xs) (L.univv n)
Proof
  simp[IndLib_def]
QED

Theorem IS3_trans:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> L.Mem x A ==> L.Mem x (L.univv n)
Proof
  simp[UnivLib_def] >> metis_tac[]
QED

Theorem IS3_image:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    (!a. L.Mem a A ==> L.Mem (FF a) (L.univv n)) ==>
    L.Mem (L.image FF A) (L.univv n)
Proof
  rw[UnivLib_def] >> first_x_assum irule >> simp[]
QED

Theorem IS3_sep:
  SetLib L ==> (!n A P. L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)) /\
    (!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z) /\
    (!TT. L.Mem TT (L.univv 0) <=> !z. L.Mem z TT ==> z = L.pt)
Proof
  simp[SetLib_def]
QED

(* Lean: Fragment.IndSpec.fitsSet_mem_univ  IndSem.lean:717 *)
Theorem IndSpec_fitsSet_mem_univ:
  IndLib L ==> ~(IndSpec_z SS ls) ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !WW. InUniv L (IndSpec_u0 SS ls) WW ==> !c. MEM c SS.toIndBase.ctors ==>
    !k. k <= LENGTH c.fields ==> L.Mem (IndSpec_fitsSet L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields)) (L.univv (IndSpec_u0 SS ls)) /\
    (!fs. IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs ==> !v. MEM v fs ==> L.Mem v (L.univv (IndSpec_u0 SS ls)))
Proof
  rpt disch_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  `UnivLib L` by metis_tac[IS3_univ] >>
  `IndSpec_u0 SS ls <> 0` by metis_tac[IndSpec_u0_ne_zero] >>
  Induct_on `k` >-
    (simp[IndSpec_fitsSet_def, UnivLib_sing_mem_univ, IS3_tuple] >>
     Cases >> simp[IndSpec_FitsFields_def]) >>
  strip_tac >>
  `k < LENGTH c.fields` by decide_tac >>
  `SUC (LENGTH c.fields - SUC k) = LENGTH c.fields - k` by decide_tac >>
  `LENGTH c.fields - SUC k < LENGTH c.fields` by decide_tac >>
  `LENGTH c.fields - 1 - k = LENGTH c.fields - SUC k` by decide_tac >>
  qabbrev_tac `f = EL (LENGTH c.fields - SUC k) c.fields` >>
  `DROP (LENGTH c.fields - SUC k) c.fields = f :: DROP (LENGTH c.fields - k) c.fields` by
    simp[Once DROP_CONS_EL, Abbr`f`] >>
  `oEL (LENGTH c.fields - 1 - k) c.fields = SOME f` by simp[oEL_THM, Abbr`f`] >>
  qpat_x_assum `k <= LENGTH c.fields ==> _` mp_tac >> impl_tac >- decide_tac >> strip_tac >>
  `!fs. IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs ==>
        L.Mem (IndSpec_fieldSet L SS M ls WW ps fs f) (L.univv (IndSpec_u0 SS ls))` by
    metis_tac[IndSpec_fieldSet_mem_univ] >>
  `!fs v. IndSpec_FitsFields L SS M ls WW ps (f::DROP (LENGTH c.fields - k) c.fields) fs ==>
          MEM v fs ==> L.Mem v (L.univv (IndSpec_u0 SS ls))` by
    (Cases >> simp[IndSpec_FitsFields_def] >> metis_tac[IS3_trans]) >>
  asm_rewrite_tac[] >> conj_tac >- (simp[IndSpec_fitsSet_def] >>
  irule UnivLib_famUnion_mem_univ >> asm_rewrite_tac[] >>
  simp[IndSpec_mem_fitsSet] >> rpt strip_tac >> gvs[untuple_tuple] >>
  irule UnivLib_famUnion_mem_univ >> asm_rewrite_tac[] >>
  conj_tac >-
    (simp[] >> rpt strip_tac >> irule UnivLib_sing_mem_univ >> asm_rewrite_tac[] >>
     irule IS3_tuple >> asm_rewrite_tac[] >> metis_tac[IndSpec_FitsFields_def]) >>
  metis_tac[]) >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.getD_mem  IndSem.lean:762 *)
Theorem IndSpec_getD_mem:
  j < IndSpec_n SS ==> MEM (List_getD SS.toIndBase.ctors j (<| name := ""; fields := []; idx := [] |> : CtorSpec)) SS.toIndBase.ctors
Proof
  simp[IndSpec_n_def, List_getD_def, oEL_THM, Option_getD_def, EL_MEM]
QED

(* Lean: Fragment.IndSpec.famOp_maps  IndSem.lean:767 *)
Theorem IndSpec_famOp_maps:
  IndLib L ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> MapsFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps)
Proof
  rw[MapsFam_def, InUniv_def] >>
  `UnivLib L` by metis_tac[IS3_univ] >>
  `SetLib L` by metis_tac[IS3_set] >>
  drule IS3_sep >> drule IS3_tag >> rpt strip_tac >>
  Cases_on `IndSpec_z SS ls` >-
    (`IndSpec_u0 SS ls = 0` by metis_tac[IndSpec_z_iff] >>
     fs[IndSpec_mem_famOp, IndSpec_Inst_def, IndSpec_ctorVal_def] >> rpt strip_tac >> simp[]) >>
  `IndSpec_u0 SS ls <> 0` by metis_tac[IndSpec_u0_ne_zero] >>
  `InUniv L (IndSpec_u0 SS ls) WW` by simp[InUniv_def] >>
  simp[IndSpec_famOp_def] >> irule listUnion_mem_univ >>
  simp[MEM_MAP, MEM_COUNT_LIST] >> rpt strip_tac >> gvs[] >>
  qabbrev_tac `c = List_getD SS.toIndBase.ctors j (<| name := ""; fields := []; idx := [] |> : CtorSpec)` >>
  `MEM c SS.toIndBase.ctors` by simp[IndSpec_getD_mem, Abbr`c`] >>
  `L.Mem (IndSpec_fitsSet L SS M ls WW ps c.fields) (L.univv (IndSpec_u0 SS ls)) /\
   (!fs v. IndSpec_FitsFields L SS M ls WW ps c.fields fs ==> MEM v fs ==> L.Mem v (L.univv (IndSpec_u0 SS ls)))` by
    (`!k. k <= LENGTH c.fields ==>
         L.Mem (IndSpec_fitsSet L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields))
               (L.univv (IndSpec_u0 SS ls)) /\
         (!fs. IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs ==>
               !v. MEM v fs ==> L.Mem v (L.univv (IndSpec_u0 SS ls)))` by
       metis_tac[IndSpec_fitsSet_mem_univ] >>
     first_x_assum (qspec_then `LENGTH c.fields` mp_tac) >> simp[] >> metis_tac[]) >>
  simp[IndSpec_ctorFibre_def] >> irule IS3_image >> asm_rewrite_tac[] >>
  conj_tac >-
    (simp[IndSpec_mem_fitsSet] >> rpt strip_tac >>
     gvs[untuple_tuple, IndSpec_ctorVal_def] >>
     qpat_x_assum `!n j x. _ ==> _ ==> L.Mem (L.tag j x) (L.univv n)` irule >>
     simp[] >> irule IS3_tuple >> simp[MEM_REVERSE] >> metis_tac[]) >>
  qpat_x_assum `!n A P. _ ==> L.Mem (L.sep A P) (L.univv n)` irule >> simp[]
QED

(* Lean: Fragment.IndSpec.constFam  IndSem.lean:816 *)
Definition IndSpec_constFam_def:
  IndSpec_constFam (Y : 'V) (vs : 'V list) = Y
End

(* Lean: Fragment.IndSpec.oneSet  IndSem.lean:819 *)
Definition IndSpec_oneSet_def:
  IndSpec_oneSet L SS ls = if IndSpec_z SS ls then L.one else UnivLib_sing L (L.tag 0 (UnivLib_empty L))
End

(* Lean: Fragment.IndSpec.oneVal  IndSem.lean:824 *)
Definition IndSpec_oneVal_def:
  IndSpec_oneVal L SS ls = if IndSpec_z SS ls then L.pt else L.tag 0 (UnivLib_empty L)
End

(* Lean: Fragment.IndSpec.oneFam  IndSem.lean:827 *)
Definition IndSpec_oneFam_def:
  IndSpec_oneFam L SS ls = IndSpec_constFam (IndSpec_oneSet L SS ls)
End

(* Lean: Fragment.IndSpec.oneVal_mem_adm  IndSem.lean:830 *)
Theorem IndSpec_oneVal_mem_adm:
  IndLib L ==> L.Mem (IndSpec_oneVal L SS ls) (IndSpec_adm L SS ls (IndSpec_oneSet L SS ls))
Proof
  strip_tac >> drule IS3_univ >> drule IS3_tag >> drule IS3_set >>
  rpt strip_tac >>
  Cases_on `IndSpec_z SS ls` >>
  simp[IndSpec_oneVal_def, IndSpec_oneSet_def, IndSpec_mem_adm, UnivLib_mem_sing] >>
  fs[SetLib_def]
QED

(* Lean: Fragment.IndSpec.oneVal_mem  IndSem.lean:839 *)
Theorem IndSpec_oneVal_mem:
  IndLib L ==> L.Mem (IndSpec_oneVal L SS ls) (IndSpec_oneSet L SS ls)
Proof
  metis_tac[IndSpec_oneVal_mem_adm, IndSpec_adm_sub, SetLib_Sub_def]
QED

(* Lean: Fragment.IndSpec.oneSet_zero  IndSem.lean:841 *)
Theorem IndSpec_oneSet_zero:
  IndLib L ==> IndSpec_z SS ls ==> L.Mem (IndSpec_oneSet L SS ls) (L.univv 0)
Proof
  rw[IndSpec_oneSet_def] >> metis_tac[IS3_set, SetLib_one_mem_univ_zero]
QED

(* Lean: Fragment.IndSpec.oneSet_mem_typeU  IndSem.lean:844 *)
Theorem IndSpec_oneSet_mem_typeU:
  IndLib L ==> L.Mem (IndSpec_oneSet L SS ls) (SetLib_typeU L (IndSpec_u0 SS ls))
Proof
  strip_tac >> drule IS3_set >> drule IS3_univ >> drule IS3_tag >> rpt strip_tac >>
  Cases_on `IndSpec_z SS ls` >-
    (`IndSpec_u0 SS ls = 0` by metis_tac[IndSpec_z_iff] >>
     simp[SetLib_mem_typeU_zero, IndSpec_oneSet_zero]) >>
  `IndSpec_u0 SS ls <> 0` by metis_tac[IndSpec_u0_ne_zero] >>
  `L.Mem (UnivLib_sing L (L.tag 0 (UnivLib_empty L))) (L.univv (IndSpec_u0 SS ls))` by
    (irule UnivLib_sing_mem_univ >> asm_rewrite_tac[] >>
     metis_tac[UnivLib_empty_mem_univ]) >>
  `UnivLib_sing L (L.tag 0 (UnivLib_empty L)) <> L.pt` by
    metis_tac[SetLib_exists_mem_pt, UnivLib_mem_sing] >>
  simp[IndSpec_oneSet_def, SetLib_mem_typeU_pos, SetLib_IsTy_def, SetLib_Strict_def,
       UnivLib_mem_sing] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.adm_oneSet  IndSem.lean:862 *)
Theorem IndSpec_adm_oneSet:
  IndLib L ==> IndSpec_adm L SS ls (IndSpec_oneSet L SS ls) = (IndSpec_oneSet L SS ls)
Proof
  strip_tac >> Cases_on `IndSpec_z SS ls` >- simp[IndSpec_adm_def] >>
  drule_then irule IndSpec_adm_eq_self >>
  drule IS3_univ >> drule IS3_tag >> rpt strip_tac >>
  gvs[IndSpec_oneSet_def, UnivLib_mem_sing] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.oneSet_mem_univ  IndSem.lean:873 *)
Theorem IndSpec_oneSet_mem_univ:
  IndLib L ==> L.Mem (IndSpec_oneSet L SS ls) (L.univv (IndSpec_u0 SS ls))
Proof
  metis_tac[IS3_set, SetLib_mem_univ_of_mem_typeU, IndSpec_oneSet_mem_typeU]
QED

(* Lean: Fragment.IndSpec.oneFam_inUniv  IndSem.lean:876 *)
Theorem IndSpec_oneFam_inUniv:
  IndLib L ==> InUniv L (IndSpec_u0 SS ls) (IndSpec_oneFam L SS ls)
Proof
  simp[InUniv_def, IndSpec_oneFam_def, IndSpec_constFam_def, IndSpec_oneSet_mem_univ]
QED

(* Lean: Fragment.IndSpec.contAt  IndSem.lean:878 *)
Definition IndSpec_contAt_def:
  IndSpec_contAt L SS M ls Y ps =
    case SS.nest of SOME N => IndSpec_pickMem L (IndSpec_classSet L SS M ls N ps Y) | NONE => L.pt
End

(* Lean: Fragment.IndSpec.toFam  IndSem.lean:885 *)
Definition IndSpec_toFam_def:
  (IndSpec_toFam L SS M ls Y y ps (f::fields) (v::vs) =
    (case f of
       Field_reflexive tele es => lamCtx L M (IndSpec_psi SS ls) (consList (IndSpec_toFam L SS M ls Y y ps fields vs) (envP L ps)) tele (\rho'. y)
     | Field_container => IndSpec_contAt L SS M ls Y ps
     | Field_ordinary A => v) :: IndSpec_toFam L SS M ls Y y ps fields vs) /\
  (IndSpec_toFam L SS M ls Y y ps _ vs = vs)
End

(* Lean: Fragment.IndSpec.consList_toFam_eq  IndSem.lean:898 *)
Theorem IndSpec_consList_toFam_eq:
  IndLib L ==> (!f. oEL i fields = SOME f ==> ~Field_isRec f) ==>
    consList (IndSpec_toFam L SS M ls Y y ps fields fs) rho i = consList fs rho i
Proof
  strip_tac >> qid_spec_tac `i` >> qid_spec_tac `fs` >> Induct_on `fields` >-
    simp[IndSpec_toFam_def] >>
  rpt gen_tac >> Cases_on `fs` >- simp[IndSpec_toFam_def] >>
  Cases_on `i` >-
    (simp[IndSpec_toFam_def, consList_def, cons_def, oEL_def] >> BasicProvers.every_case_tac >> gvs[Field_isRec_def]) >>
  simp[IndSpec_toFam_def, consList_def, cons_def, oEL_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.interp_toFam  IndSem.lean:916 *)
Theorem IndSpec_interp_toFam:
  IndLib L ==> LENGTH ys = d ==>
    (!i f. oEL i fields = SOME f ==> Field_isRec f ==> ~Expr_usesVar (d + i) e) ==>
    interp L M (IndSpec_psi SS ls) (consList ys (consList (IndSpec_toFam L SS M ls Y y ps fields fs) rho)) e =
    interp L M (IndSpec_psi SS ls) (consList ys (consList fs rho)) e
Proof
  rpt strip_tac >> `SetLib L` by metis_tac[IS3_set] >>
  irule interp_usesVar >> asm_rewrite_tac[] >>
  rpt strip_tac >> Cases_on `i < LENGTH ys` >- simp[consList_lt] >>
  qabbrev_tac `j = i - LENGTH ys` >>
  `i = j + LENGTH ys` by (simp[Abbr`j`] >> decide_tac) >>
  gvs[consList_ge] >> irule IndSpec_consList_toFam_eq >>
  rw[] >> metis_tac[ADD_COMM]
QED

(* Lean: Fragment.IndSpec.ListNoRecDep  IndSem.lean:941 *)
Definition IndSpec_ListNoRecDep_def:
  IndSpec_ListNoRecDep fields <=> !i f. oEL i fields = SOME f ==> IndSpec_fieldNoRecDep (DROP (i + 1) fields) f
End

(* Lean: Fragment.IndSpec.ListNoRecDep.tail  IndSem.lean:946 *)
Theorem IndSpec_ListNoRecDep_tail:
  IndSpec_ListNoRecDep (f::fields) ==> IndSpec_ListNoRecDep fields
Proof
  rw[IndSpec_ListNoRecDep_def] >>
  first_x_assum (qspecl_then [`SUC i`,`f'`] mp_tac) >>
  simp[oEL_def, GSYM ADD1, DROP]
QED

(* Lean: Fragment.IndSpec.ListNoRecDep.head  IndSem.lean:951 *)
Theorem IndSpec_ListNoRecDep_head:
  IndSpec_ListNoRecDep (f::fields) ==> IndSpec_fieldNoRecDep fields f
Proof
  simp[IndSpec_ListNoRecDep_def] >> disch_then (qspecl_then [`0`,`f`] mp_tac) >>
  simp[oEL_def, DROP]
QED
