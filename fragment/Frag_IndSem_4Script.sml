Theory Frag_IndSem_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3

Theorem indsem4_libs[local]:
  IndLib L ==> UnivLib L /\ SetLib L
Proof
  rw[IndLib_def] >> fs[UnivLib_def]
QED

Theorem indsem4_mem_image[local]:
  UnivLib L ==> (L.Mem z (L.image f A) <=> ?w. L.Mem w A /\ z = f w)
Proof
  strip_tac >> fs[UnivLib_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.noRecDep_drop  IndSem.lean:956 *)
Theorem IndSpec_noRecDep_drop:
  IndSpec_NoRecDep SS ==> !c. MEM c SS.toIndBase.ctors ==> !m. IndSpec_ListNoRecDep (DROP m c.fields)
Proof
  rw[IndSpec_NoRecDep_def, IndSpec_ListNoRecDep_def, oEL_DROP, DROP_DROP_T] >>
  metis_tac[ADD_ASSOC]
QED

Theorem indsem4_interp_ordinary[local]:
  IndLib L ==> IndSpec_fieldNoRecDep fields (Field_ordinary A) ==>
    interp L M (IndSpec_psi SS ls) (consList (IndSpec_toFam L SS M ls Y y ps fields fs) (envP L ps)) A =
    interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) A
Proof
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [consList_def]
    (Q.INST [`ys` |-> `[]`, `d` |-> `0`] IndSpec_interp_toFam)) >>
  fs[IndSpec_fieldNoRecDep_def]
QED

(* Lean: Fragment.IndSpec.FitsFields_toFam  IndSem.lean:966 *)
Theorem IndSpec_FitsFields_toFam:
  IndLib L ==> IndSpec_ContOk L SS M ls ps ==> !WW. InUniv L (IndSpec_u0 SS ls) WW ==> !Y y. L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==> L.Mem y (IndSpec_adm L SS ls Y) ==>
    (IndSpec_z SS ls ==> L.Mem Y (L.univv 0)) ==> !fields fs. IndSpec_ListNoRecDep fields ==> IndSpec_FitsFields L SS M ls WW ps fields fs ==>
    IndSpec_FitsFields L SS M ls (IndSpec_constFam Y) ps fields (IndSpec_toFam L SS M ls Y y ps fields fs)
Proof
  ntac 2 disch_tac >> gen_tac >> disch_tac >> ntac 2 gen_tac >> ntac 3 disch_tac >>
  imp_res_tac indsem4_libs >>
  Induct_on `fields` >> gen_tac >> Cases_on `fs` >> simp[IndSpec_FitsFields_def, IndSpec_toFam_def] >>
  rpt strip_tac
  >- metis_tac[IndSpec_ListNoRecDep_tail]
  >> imp_res_tac IndSpec_ListNoRecDep_head >> Cases_on `h` >>
  fs[IndSpec_fieldSet_def, IndSpec_constFam_def]
  >- simp[indsem4_interp_ordinary]
  >- (Cases_on `l` >-
      (simp[lamCtx_def, piCtx_def, IndSpec_reflBody_def] >>
       metis_tac[IndSpec_adm_sub, SetLib_Sub_def]) >>
      irule lamCtx_mem_piCtx >> simp[] >> conj_tac
      >- simp[IndSpec_IsTy_reflBody] >>
      simp[IndSpec_reflBody_def])
  >> Cases_on `SS.nest` >> fs[IndSpec_contAt_def]
  >- metis_tac[UnivLib_not_mem_empty]
  >> irule IndSpec_pickMem_mem >> simp[] >>
  rename1 `SS.nest = SOME N` >>
  qpat_x_assum `IndSpec_ContOk L SS M ls ps`
    (mp_tac o Q.SPEC `N` o REWRITE_RULE [IndSpec_ContOk_def]) >>
  simp[] >> disch_then (strip_assume_tac o REWRITE_RULE [IndSpec_ContClause_def]) >>
  qpat_x_assum `!X Y. _`
    (qspecl_then [`WW (IndSpec_memberIdx L SS M ls N ps)`, `Y`] mp_tac) >>
  fs[InUniv_def] >> metis_tac[]
QED

Theorem indsem4_interp_refl[local]:
  IndLib L ==> IndSpec_fieldNoRecDep fields (Field_reflexive tele es) ==>
    oEL t tele = SOME A ==> LENGTH vs = LENGTH tele - 1 - t ==>
    interp L M (IndSpec_psi SS ls)
      (consList vs (consList (IndSpec_toFam L SS M ls Y y ps fields fs) (envP L ps))) A =
    interp L M (IndSpec_psi SS ls) (consList vs (consList fs (envP L ps))) A
Proof
  rpt strip_tac >> irule IndSpec_interp_toFam >> simp[] >>
  fs[IndSpec_fieldNoRecDep_def] >> metis_tac[]
QED

Theorem indsem4_refl_congr[local]:
  IndLib L ==> IndSpec_fieldNoRecDep fields (Field_reflexive tele es) ==>
  !m. (!ys. FitsVals L M (IndSpec_psi SS ls) (consList fs (envP L ps)) (DROP m tele) ys <=>
             FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_toFam L SS M ls Y y ps fields fs) (envP L ps)) (DROP m tele) ys) /\
  ctxSet L M (IndSpec_psi SS ls) (consList fs (envP L ps)) (DROP m tele) =
  ctxSet L M (IndSpec_psi SS ls) (consList (IndSpec_toFam L SS M ls Y y ps fields fs) (envP L ps)) (DROP m tele)
Proof
  rpt (gen_tac ORELSE disch_tac) >> irule ctxSet_congr >> simp[] >>
  rw[oEL_DROP] >> sym_tac >> irule indsem4_interp_refl >> simp[] >>
  qexistsl_tac [`es`, `m + i`, `tele`] >> simp[] >>
  imp_res_tac indsem4_libs >> drule_all FitsVals_length >>
  simp[LENGTH_DROP] >> decide_tac
QED

(* Lean: Fragment.IndSpec.ctxSet_toFam  IndSem.lean:1007 *)
Theorem IndSpec_ctxSet_toFam:
  IndLib L ==> IndSpec_fieldNoRecDep fields (Field_reflexive tele es) ==>
    ctxSet L M (IndSpec_psi SS ls) (consList fs (envP L ps)) tele = ctxSet L M (IndSpec_psi SS ls) (consList (IndSpec_toFam L SS M ls Y y ps fields fs) (envP L ps)) tele
Proof
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [DROP_0]
    (DISCH_ALL (CONJUNCT2 (Q.SPEC `0` (UNDISCH (UNDISCH indsem4_refl_congr)))))) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.domsBounded_of_fam  IndSem.lean:1019 *)
Theorem IndSpec_domsBounded_of_fam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_ContOk L SS M ls ps ==> (~(IndSpec_z SS ls) ==> L.Mem Y (L.univv (IndSpec_u0 SS ls))) ==> L.Mem y (IndSpec_adm L SS ls Y) ==>
    (~(IndSpec_z SS ls) ==> !c. MEM c SS.toIndBase.ctors ==> !k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
      !fs. IndSpec_FitsFields L SS M ls (IndSpec_constFam Y) ps (DROP (LENGTH c.fields - k) c.fields) fs ==>
      case f of
        Field_ordinary A => L.Mem (interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) A) (L.univv (IndSpec_u0 SS ls))
      | Field_reflexive tele es => !t TT. oEL t tele = SOME TT ==> !ys.
          FitsVals L M (IndSpec_psi SS ls) (consList fs (envP L ps)) (DROP (t + 1) tele) ys ==>
          L.Mem (interp L M (IndSpec_psi SS ls) (consList ys (consList fs (envP L ps))) TT) (L.univv (IndSpec_u0 SS ls))
      | Field_container => T) ==>
    IndSpec_DomsBounded L SS M ls ps
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  rw[IndSpec_DomsBounded_def] >>
  `IndSpec_ListNoRecDep (DROP (LENGTH c.fields - k) c.fields)` by
    metis_tac[IndSpec_noRecDep_drop] >>
  `IndSpec_FitsFields L SS M ls (IndSpec_constFam Y) ps (DROP (LENGTH c.fields - k) c.fields)
      (IndSpec_toFam L SS M ls Y y ps (DROP (LENGTH c.fields - k) c.fields) fs)` by
    (irule IndSpec_FitsFields_toFam >> simp[] >> metis_tac[]) >>
  `IndSpec_fieldNoRecDep (DROP (LENGTH c.fields - k) c.fields) f` by
    (`LENGTH c.fields - 1 - k + 1 = LENGTH c.fields - k` by decide_tac >>
     fs[IndSpec_NoRecDep_def] >> metis_tac[]) >>
  qpat_x_assum `~IndSpec_z SS ls ==> !c. _` (mp_tac o UNDISCH) >>
  disch_then (qspecl_then [`c`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`k`, `f`] mp_tac) >> simp[] >>
  disch_then (qspec_then `IndSpec_toFam L SS M ls Y y ps (DROP (LENGTH c.fields - k) c.fields) fs` mp_tac) >> simp[] >>
  Cases_on `f` >> simp[]
  >- simp[indsem4_interp_ordinary]
  >> rpt strip_tac >>
  imp_res_tac indsem4_libs >>
  `LENGTH ys = LENGTH l - 1 - t` by
    (drule_all FitsVals_length >> simp[LENGTH_DROP] >> decide_tac) >>
  `FitsVals L M (IndSpec_psi SS ls)
     (consList (IndSpec_toFam L SS M ls Y y ps (DROP (LENGTH c.fields - k) c.fields) fs) (envP L ps))
     (DROP (t + 1) l) ys` by
    (irule (DISCH_ALL (#1 (EQ_IMP_RULE (SPEC_ALL (CONJUNCT1
       (SPEC_ALL (UNDISCH (UNDISCH indsem4_refl_congr)))))))) >> metis_tac[]) >>
  `interp L M (IndSpec_psi SS ls)
     (consList ys (consList (IndSpec_toFam L SS M ls Y y ps (DROP (LENGTH c.fields - k) c.fields) fs) (envP L ps))) TT =
     interp L M (IndSpec_psi SS ls) (consList ys (consList fs (envP L ps))) TT` by
    (irule indsem4_interp_refl >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.ctorBound  IndSem.lean:1080 *)
Definition IndSpec_ctorBound_def:
  IndSpec_ctorBound L SS M ls ps (c : CtorSpec) =
    listUnion L (MAP (\k. case oEL (LENGTH c.fields - 1 - k) c.fields of
        SOME (Field_reflexive tele es) => UnivLib_famUnion L (IndSpec_fitsSet L SS M ls (IndSpec_oneFam L SS ls) ps (DROP (LENGTH c.fields - k) c.fields)) (\t.
          L.image (pcons L (L.nat k)) (ctxSet L M (IndSpec_psi SS ls) (consList (untuple L t) (envP L ps)) tele))
      | SOME Field_container => L.image (pcons L (L.nat k)) (IndSpec_classBound L SS)
      | _ => (UnivLib_empty L)) (COUNT_LIST (LENGTH c.fields)))
End

(* Lean: Fragment.IndSpec.bound  IndSem.lean:1099 *)
Definition IndSpec_bound_def:
  IndSpec_bound L SS M ls ps =
    listUnion L (MAP (\j. IndSpec_ctorBound L SS M ls ps (List_getD SS.toIndBase.ctors j (<| name := ""; fields := []; idx := [] |> : CtorSpec))) (COUNT_LIST (IndSpec_n SS)))
End

Theorem indsem4_code_image_mem_univ[local]:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    L.Mem (L.image (pcons L (L.nat k)) A) (L.univv n)
Proof
  rpt strip_tac >>
  `UnivLib L` by metis_tac[indsem4_libs] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [UnivLib_def]) >>
  first_x_assum irule >> simp[] >>
  metis_tac[pcons_mem_univ, nat_mem_univ]
QED

(* Lean: Fragment.IndSpec.bound_mem_univ  IndSem.lean:1104 *)
Theorem IndSpec_bound_mem_univ:
  IndLib L ==> ~(IndSpec_z SS ls) ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> L.Mem (IndSpec_bound L SS M ls ps) (L.univv (IndSpec_u0 SS ls))
Proof
  rpt strip_tac >> imp_res_tac indsem4_libs >> imp_res_tac IndSpec_u0_ne_zero >>
  simp[IndSpec_bound_def] >> irule listUnion_mem_univ >> simp[MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  rpt strip_tac >> imp_res_tac IndSpec_getD_mem >>
  rename1 `MEM c SS.toIndBase.ctors` >>
  simp[IndSpec_ctorBound_def] >> irule listUnion_mem_univ >> simp[MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  rpt strip_tac >>
  BasicProvers.TOP_CASE_TAC >> simp[UnivLib_empty_mem_univ] >>
  BasicProvers.TOP_CASE_TAC >> simp[UnivLib_empty_mem_univ, indsem4_code_image_mem_univ, IndSpec_classBound_mem_univ] >>
  irule UnivLib_famUnion_mem_univ >> simp[] >>
  `InUniv L (IndSpec_u0 SS ls) (IndSpec_oneFam L SS ls)` by simp[IndSpec_oneFam_inUniv] >>
  `k <= LENGTH c.fields` by decide_tac >>
  conj_tac >| [ALL_TAC, metis_tac[IndSpec_fitsSet_mem_univ]] >>
  simp[IndSpec_mem_fitsSet, PULL_EXISTS, untuple_tuple] >>
  rpt strip_tac >> irule indsem4_code_image_mem_univ >> simp[] >>
  irule (DISCH_ALL (CONJUNCT1 (UNDISCH (UNDISCH (UNDISCH ctxSet_mem_univ))))) >> simp[] >>
  qpat_x_assum `IndSpec_DomsBounded L SS M ls ps` (assume_tac o UNDISCH o REWRITE_RULE [IndSpec_DomsBounded_def]) >>
  first_x_assum (qspecl_then [`IndSpec_oneFam L SS ls`] mp_tac) >> simp[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`k`, `Field_reflexive l l0`] mp_tac) >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.instSupp  IndSem.lean:1157 *)
Definition IndSpec_instSupp_def:
  IndSpec_instSupp L SS M ls ps (c : CtorSpec) fs Bk =
    listUnion L (MAP (\k. case oEL (LENGTH c.fields - 1 - k) c.fields of
        SOME (Field_reflexive tele es) => L.image (pcons L (L.nat k)) (ctxSet L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele)
      | SOME Field_container => L.image (pcons L (L.nat k)) (Bk k)
      | _ => (UnivLib_empty L)) (COUNT_LIST (LENGTH c.fields)))
End

(* Lean: Fragment.IndSpec.instOcc  IndSem.lean:1167 *)
Definition IndSpec_instOcc_def:
  IndSpec_instOcc L SS M ls ps (c : CtorSpec) fs gk b =
    let k = UnivLib_idx L (pfst L b) in
    case oEL (LENGTH c.fields - 1 - k) c.fields of
      SOME (Field_reflexive tele es) =>
        (IndSpec_idxVals L SS M ls (consList (untuple L (psnd L b)) (consList (IndSpec_earlier fs k) (envP L ps))) es,
         appList L (IndSpec_fieldVal L fs k) (REVERSE (untuple L (psnd L b))))
    | SOME Field_container =>
        (case SS.nest of SOME N => (IndSpec_memberIdx L SS M ls N ps, gk k (psnd L b)) | NONE => ([], L.pt))
    | _ => ([], L.pt)
End

(* Lean: Fragment.IndSpec.mem_instSupp'  IndSem.lean:1184 *)
Theorem IndSpec_mem_instSupp':
  IndLib L ==> (L.Mem b (IndSpec_instSupp L SS M ls ps c fs Bk) <=>
    (?k tele es ys. oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es) /\ k < LENGTH c.fields /\
      FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys /\ b = pcons L (L.nat k) (L.tuple ys)) \/
    (?k b'. oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container /\ k < LENGTH c.fields /\
      L.Mem b' (Bk k) /\ b = pcons L (L.nat k) b'))
Proof
  strip_tac >> imp_res_tac indsem4_libs >>
  simp[IndSpec_instSupp_def, mem_listUnion, MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (qpat_x_assum `L.Mem b _` mp_tac >>
      Cases_on `oEL (LENGTH c.fields - 1 - k) c.fields` >>
      gvs[UnivLib_not_mem_empty] >> Cases_on `x` >>
      gvs[UnivLib_not_mem_empty, indsem4_mem_image, mem_ctxSet] >> metis_tac[])
  >- (qexists_tac `k` >> simp[indsem4_mem_image, mem_ctxSet] >> metis_tac[])
  >- (qexists_tac `k` >> simp[indsem4_mem_image] >> metis_tac[])
QED

(* Lean: Fragment.IndSpec.instOcc_code  IndSem.lean:1219 *)
Theorem IndSpec_instOcc_code:
  IndLib L ==> oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_reflexive tele es) ==> !ys.
    IndSpec_instOcc L SS M ls ps c fs gk (pcons L (L.nat k) (L.tuple ys)) =
    (IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es, appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
Proof
  strip_tac >> imp_res_tac indsem4_libs >>
  simp[IndSpec_instOcc_def, pfst_pcons, psnd_pcons, UnivLib_idx_nat, untuple_tuple]
QED

(* Lean: Fragment.IndSpec.instOcc_code_cont  IndSem.lean:1229 *)
Theorem IndSpec_instOcc_code_cont:
  IndLib L ==> oEL (LENGTH c.fields - 1 - k) c.fields = SOME Field_container ==> !N. SS.nest = SOME N ==> !b'.
    IndSpec_instOcc L SS M ls ps c fs gk (pcons L (L.nat k) b') = (IndSpec_memberIdx L SS M ls N ps, gk k b')
Proof
  strip_tac >> imp_res_tac indsem4_libs >>
  simp[IndSpec_instOcc_def, pfst_pcons, psnd_pcons, UnivLib_idx_nat]
QED
