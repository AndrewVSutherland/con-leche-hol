Theory Frag_IndSem_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1

(* Lean: Fragment.IndSpec.natsBelow  IndSem.lean:398 *)
Definition IndSpec_natsBelow_def:
  IndSpec_natsBelow (L : 'V lib) n = L.sep L.omega (\z. UnivLib_idx L z < n)
End

(* Lean: Fragment.IndSpec.mem_natsBelow  IndSem.lean:401 *)
Theorem IndSpec_mem_natsBelow:
  IndLib L ==> (L.Mem z (IndSpec_natsBelow L n) <=> ?k. k < n /\ z = L.nat k)
Proof
  strip_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  `SetLib L` by fs[UnivLib_def] >>
  `!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z` by fs[SetLib_def] >>
  `!z. L.Mem z L.omega <=> ?k. z = L.nat k` by fs[UnivLib_def] >>
  simp[IndSpec_natsBelow_def] >> eq_tac >> rw[] >>
  metis_tac[UnivLib_idx_nat]
QED

(* Lean: Fragment.IndSpec.natsBelow_mem_univ  IndSem.lean:411 *)
Theorem IndSpec_natsBelow_mem_univ:
  IndLib L ==> n <> 0 ==> !m. L.Mem (IndSpec_natsBelow L m) (L.univv n)
Proof
  rpt strip_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  `SetLib L` by fs[UnivLib_def] >>
  `L.Mem L.omega (L.univv n)` by fs[UnivLib_def] >>
  `!n A P. L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)` by fs[SetLib_def] >>
  simp[IndSpec_natsBelow_def]
QED

(* Lean: Fragment.IndSpec.pickMem  IndSem.lean:414 *)
Definition IndSpec_pickMem_def:
  IndSpec_pickMem (L : 'V lib) A = if (?v. L.Mem v A) then (@v. L.Mem v A) else L.pt
End

(* Lean: Fragment.IndSpec.pickMem_mem  IndSem.lean:418 *)
Theorem IndSpec_pickMem_mem:
  IndLib L ==> (?v. L.Mem v A) ==> L.Mem (IndSpec_pickMem L A) A
Proof
  rpt disch_tac >> simp[IndSpec_pickMem_def] >> CONV_TAC SELECT_CONV >> first_assum ACCEPT_TAC
QED

(* Lean: Fragment.NestInfo.maxFields  IndSem.lean:421 *)
Definition NestInfo_maxFields_def:
  NestInfo_maxFields (N : NestInfo) = FOLDR (\(c : CtorSpec) m. MAX (LENGTH c.fields) m) 0 N.K.ctors
End

(* Lean: Fragment.IndSpec.length_le_foldr_max  IndSem.lean:427 *)
Theorem IndSpec_length_le_foldr_max:
  MEM (c : CtorSpec) cs ==> LENGTH c.fields <= FOLDR (\c m. MAX (LENGTH c.fields) m) 0 cs
Proof
  Induct_on `cs` >> simp[MAX_LE] >> metis_tac[LESS_EQ_REFL]
QED

(* Lean: Fragment.NestInfo.length_le_maxFields  IndSem.lean:437 *)
Theorem NestInfo_length_le_maxFields:
  MEM (c : CtorSpec) N.K.ctors ==> LENGTH c.fields <= NestInfo_maxFields N
Proof
  simp[NestInfo_maxFields_def, IndSpec_length_le_foldr_max]
QED

(* Lean: Fragment.IndSpec.classBound  IndSem.lean:441 *)
Definition IndSpec_classBound_def:
  IndSpec_classBound L (SS : IndSpec) =
    (case SS.nest of SOME N => accPaths L (IndSpec_natsBelow L (NestInfo_maxFields N)) | NONE => (UnivLib_empty L))
End

(* Lean: Fragment.IndSpec.classBound_mem_univ  IndSem.lean:451 *)
Theorem IndSpec_classBound_mem_univ:
  IndLib L ==> n <> 0 ==> L.Mem (IndSpec_classBound L SS) (L.univv n)
Proof
  rpt strip_tac >> `UnivLib L` by fs[IndLib_def] >>
  Cases_on `SS.nest` >>
  simp[IndSpec_classBound_def, UnivLib_empty_mem_univ, accPaths_mem_univ, IndSpec_natsBelow_mem_univ]
QED

(* Lean: Fragment.IndSpec.ContClause  IndSem.lean:457 *)
Definition IndSpec_ContClause_def:
  IndSpec_ContClause L SS M ls N ps <=>
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> L.Mem (IndSpec_classSet L SS M ls N ps X) (L.univv (IndSpec_u0 SS ls))) /\
    (!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> !v. L.Mem v (IndSpec_classSet L SS M ls N ps X) ==>
      ?B g. SetLib_Sub L B (IndSpec_classBound L SS) /\ (!b. L.Mem b B ==> L.Mem (g b) X) /\
      (!X'. L.Mem X' (L.univv (IndSpec_u0 SS ls)) ==> (!b. L.Mem b B ==> L.Mem (g b) X') ==> L.Mem v (IndSpec_classSet L SS M ls N ps X'))) /\
    (!X Y. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==> (?y. L.Mem y (IndSpec_adm L SS ls Y)) ==>
      (?v. L.Mem v (IndSpec_classSet L SS M ls N ps X)) ==> ?v. L.Mem v (IndSpec_classSet L SS M ls N ps Y))
End

(* Lean: Fragment.IndSpec.ContClause.mono  IndSem.lean:478 *)
Theorem IndSpec_ContClause_mono:
  IndLib L ==> IndSpec_ContClause L SS M ls N ps ==> !X Y. SetLib_Sub L X Y ==> L.Mem X (L.univv (IndSpec_u0 SS ls)) ==> L.Mem Y (L.univv (IndSpec_u0 SS ls)) ==>
    SetLib_Sub L (IndSpec_classSet L SS M ls N ps X) (IndSpec_classSet L SS M ls N ps Y)
Proof
  rw[IndSpec_ContClause_def, SetLib_Sub_def] >>
  qpat_x_assum `!X. _ ==> !v. _ ==> _` (qspecl_then [`X`] mp_tac) >>
  simp[] >> disch_then (qspec_then `x` mp_tac) >> simp[] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.ContOk  IndSem.lean:489 *)
Definition IndSpec_ContOk_def:
  IndSpec_ContOk L SS M ls ps <=> !N. SS.nest = SOME N ==> IndSpec_ContClause L SS M ls N ps
End

(* Lean: Fragment.IndSpec.contOk_of_plain  IndSem.lean:493 *)
Theorem IndSpec_contOk_of_plain:
  IndLib L ==> SS.nest = NONE ==> !ps. IndSpec_ContOk L SS M ls ps
Proof
  simp[IndSpec_ContOk_def]
QED

(* Lean: Fragment.IndSpec.fitsSet  IndSem.lean:500 *)
Definition IndSpec_fitsSet_def:
  (IndSpec_fitsSet L SS M ls WW ps [] = UnivLib_sing L (L.tuple [])) /\
  (IndSpec_fitsSet L SS M ls WW ps (f::fields) = UnivLib_famUnion L (IndSpec_fitsSet L SS M ls WW ps fields) (\t.
    UnivLib_famUnion L (IndSpec_fieldSet L SS M ls WW ps (untuple L t) f) (\v. UnivLib_sing L (L.tuple (v::untuple L t)))))
End

(* Lean: Fragment.IndSpec.mem_fitsSet  IndSem.lean:509 *)
Theorem IndSpec_mem_fitsSet:
  IndLib L ==> (L.Mem x (IndSpec_fitsSet L SS M ls WW ps fields) <=> ?fs. IndSpec_FitsFields L SS M ls WW ps fields fs /\ x = L.tuple fs)
Proof
  strip_tac >> `UnivLib L` by fs[IndLib_def] >>
  qid_spec_tac `x` >> Induct_on `fields`
  >- (simp[IndSpec_fitsSet_def, UnivLib_mem_sing] >> gen_tac >> eq_tac
      >- (strip_tac >> qexists_tac `[]` >> simp[IndSpec_FitsFields_def]) >>
      strip_tac >> Cases_on `fs` >> fs[IndSpec_FitsFields_def]) >>
  simp[IndSpec_fitsSet_def, UnivLib_mem_famUnion, UnivLib_mem_sing] >>
  rpt gen_tac >> eq_tac
  >- (strip_tac >> gvs[untuple_tuple] >>
      qexists_tac `v::fs` >> simp[IndSpec_FitsFields_def]) >>
  strip_tac >> Cases_on `fs` >> gvs[IndSpec_FitsFields_def] >>
  qexists_tac `L.tuple t` >> simp[untuple_tuple] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.ctorFibre  IndSem.lean:535 *)
Definition IndSpec_ctorFibre_def:
  IndSpec_ctorFibre L SS M ls WW ps iss j (c : CtorSpec) =
    L.image (\t. IndSpec_ctorVal L SS ls j (untuple L t))
      (L.sep (IndSpec_fitsSet L SS M ls WW ps c.fields) (\t. iss = IndSpec_idxVals L SS M ls (consList (untuple L t) (envP L ps)) c.idx))
End

(* Lean: Fragment.IndSpec.famOp  IndSem.lean:544 *)
Definition IndSpec_famOp_def:
  IndSpec_famOp L SS M ls ps WW iss = listUnion L (MAP (\j. IndSpec_ctorFibre L SS M ls WW ps iss j (List_getD SS.toIndBase.ctors j (<| name := ""; fields := []; idx := [] |> : CtorSpec)))
    (COUNT_LIST (IndSpec_n SS)))
End

(* Lean: Fragment.IndSpec.Inst  IndSem.lean:551 *)
Definition IndSpec_Inst_def:
  IndSpec_Inst L SS M ls WW ps iss x <=>
    ?j c fs. oEL j SS.toIndBase.ctors = SOME c /\ IndSpec_FitsFields L SS M ls WW ps c.fields fs /\
      iss = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx /\ x = IndSpec_ctorVal L SS ls j fs
End

(* Lean: Fragment.IndSpec.mem_famOp  IndSem.lean:560 *)
Theorem IndSpec_mem_famOp:
  IndLib L ==> (L.Mem x (IndSpec_famOp L SS M ls ps WW iss) <=> IndSpec_Inst L SS M ls WW ps iss x)
Proof
  strip_tac >> `UnivLib L` by fs[IndLib_def] >>
  `SetLib L` by fs[UnivLib_def] >>
  `!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z` by fs[SetLib_def] >>
  `!f A z. L.Mem z (L.image f A) <=> ?t. L.Mem t A /\ z = f t` by fs[UnivLib_def] >>
  simp[IndSpec_famOp_def, IndSpec_Inst_def, mem_listUnion, MEM_MAP, MEM_COUNT_LIST,
       IndSpec_n_def, List_getD_def, oEL_EQ_EL, oEL_THM, Option_getD_def] >>
  eq_tac >> strip_tac
  >- (gvs[IndSpec_ctorFibre_def, IndSpec_mem_fitsSet] >>
      rpt (qpat_x_assum `?z. _` strip_assume_tac) >> gvs[untuple_tuple] >>
      qexistsl_tac [`j`,`fs`] >> simp[]) >>
  qexists_tac `IndSpec_ctorFibre L SS M ls WW ps iss j (EL j SS.toIndBase.ctors)` >>
  conj_tac >- (qexists_tac `j` >> simp[]) >>
  simp[IndSpec_ctorFibre_def, IndSpec_mem_fitsSet] >>
  qexists_tac `L.tuple fs` >> simp[untuple_tuple] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.fibre_mem_univ_zero  IndSem.lean:592 *)
Theorem IndSpec_fibre_mem_univ_zero:
  IndLib L ==> InUniv L (IndSpec_u0 SS ls) WW ==> IndSpec_z SS ls ==> !(iss : 'V list). L.Mem (WW iss) (L.univv 0)
Proof
  simp[InUniv_def, IndSpec_z_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.DomsBounded  IndSem.lean:601 *)
Definition IndSpec_DomsBounded_def:
  IndSpec_DomsBounded L SS M ls ps <=> (~(IndSpec_z SS ls) ==> !WW. InUniv L (IndSpec_u0 SS ls) WW ==> !c. MEM c SS.toIndBase.ctors ==> !k f.
    oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==> !fs. IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs ==>
    case f of
      Field_ordinary A => L.Mem (interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) A) (L.univv (IndSpec_u0 SS ls))
    | Field_reflexive tele es => !t TT. oEL t tele = SOME TT ==> !ys.
        FitsVals L M (IndSpec_psi SS ls) (consList fs (envP L ps)) (DROP (t + 1) tele) ys ==>
        L.Mem (interp L M (IndSpec_psi SS ls) (consList ys (consList fs (envP L ps))) TT) (L.univv (IndSpec_u0 SS ls))
    | Field_container => T)
End

(* Lean: Fragment.IndSpec.u₀_ne_zero  IndSem.lean:624 *)
Theorem IndSpec_u0_ne_zero:
  ~(IndSpec_z SS ls) ==> (IndSpec_u0 SS ls) <> 0
Proof
  simp[IndSpec_z_def]
QED

(* Lean: Fragment.IndSpec.adm_congr_ls  IndSem.lean:632 *)
Theorem IndSpec_adm_congr_ls:
  IndLib L ==> (IndSpec_psi SS ls) = IndSpec_psi SS ls' ==> IndSpec_adm L SS ls = IndSpec_adm L SS ls'
Proof
  rpt disch_tac >> simp[FUN_EQ_THM, IndSpec_adm_def, IndSpec_z_def, IndSpec_u0_def]
QED

(* Lean: Fragment.IndSpec.fieldSet_mem_univ  IndSem.lean:698 *)
Theorem IndSpec_fieldSet_mem_univ:
  IndLib L ==> ~(IndSpec_z SS ls) ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !WW. InUniv L (IndSpec_u0 SS ls) WW ==> !c. MEM c SS.toIndBase.ctors ==>
    !k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==> !fs. IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs ==>
    L.Mem (IndSpec_fieldSet L SS M ls WW ps fs f) (L.univv (IndSpec_u0 SS ls))
Proof
  rw[IndSpec_DomsBounded_def, InUniv_def, IndSpec_ContOk_def] >>
  `UnivLib L` by fs[IndLib_def] >> `SetLib L` by fs[UnivLib_def] >>
  qpat_x_assum `!WW. _ ==> !c. _ ==> _` (qspec_then `WW` mp_tac) >>
  simp[] >> disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`k`,`f`] mp_tac) >> simp[] >>
  disch_then (qspec_then `fs` mp_tac) >> simp[] >>
  Cases_on `f` >> simp[IndSpec_fieldSet_def]
  >- (strip_tac >> irule piCtx_mem_univ >>
      simp[IndSpec_u0_ne_zero, IndSpec_reflBody_mem_univ] >> first_assum ACCEPT_TAC) >>
  Cases_on `SS.nest` >> simp[UnivLib_empty_mem_univ] >>
  fs[IndSpec_ContClause_def] >> metis_tac[]
QED
