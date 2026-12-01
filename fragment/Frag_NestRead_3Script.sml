Theory Frag_NestRead_3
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
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2

Libs intLib

(* Lean: Fragment.IndSpec.map_valOf_eq  NestRead.lean:551 *)
Theorem IndSpec_map_valOf_eq:
  !ps. ALL_DISTINCT ps ==> !ls. LENGTH ls = LENGTH ps ==> MAP (valOf ps ls) ps = ls
Proof
  Induct >- simp[] >>
  gen_tac >> strip_tac >> Cases >> simp[] >> strip_tac >>
  rename1 `valOf (p::ps) (l::ls) p = l /\ _` >>
  conj_tac >- simp[valOf_def, ZIP_def, ALOOKUP_def, Option_getD_def] >>
  `MAP (valOf (p::ps) (l::ls)) ps = MAP (valOf ps ls) ps` by
    (irule MAP_CONG >> simp[valOf_def, ZIP_def, ALOOKUP_def] >>
     rpt strip_tac >> `p <> x` by metis_tac[ALL_DISTINCT] >> simp[]) >>
  metis_tac[ALL_DISTINCT]
QED

(* Lean: Fragment.IndSpec.ihSetN  NestRead.lean:571 *)
Definition IndSpec_ihSetN_def:
  (IndSpec_ihSetN (L : 'V lib) SS M phi ps m m1 fs (k,Field_reflexive tele es) =
    piCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList (IndSpec_earlier fs k) (envP L ps)) tele (\rho'.
      appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) rho' es) ++
        [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))]))) /\
  (IndSpec_ihSetN L SS M phi ps m m1 fs (k,Field_ordinary A) = L.pt) /\
  (IndSpec_ihSetN L SS M phi ps m m1 fs (k,Field_container) = appList L m1 [IndSpec_fieldVal L fs k])
End

(* Lean: Fragment.IndSpec.IhTypedN_iff  NestRead.lean:584 *)
Theorem IndSpec_IhTypedN_iff:
  !SS (L : 'V lib) M phi ps ex fs kf. IndLib L ==> Field_isRec (SND kf) ==>
  !ih. (IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps ex fs kf ih <=>
  L.Mem ih (IndSpec_ihSetN L SS M phi ps ex.m ex.m1 fs kf))
Proof
  rpt gen_tac >> PairCases_on `kf` >> Cases_on `kf1` >>
  simp[Field_isRec_def, IndSpec_IhTypedN_def, IndSpec_ihSetN_def]
QED

(* Lean: Fragment.IndSpec.ctxFrom  NestRead.lean:597 *)
Definition IndSpec_ctxFrom_def:
  (IndSpec_ctxFrom (TT : CtorSpec -> num -> Expr) [] j = []) /\
  (IndSpec_ctxFrom TT (c::cs) j = IndSpec_ctxFrom TT cs (j + 1) ++ [TT c j])
End

(* Lean: Fragment.IndSpec.ctxFrom_eq  NestRead.lean:604 *)
Theorem IndSpec_ctxFrom_eq:
  !TT cs j. REVERSE (MAP (\i. TT (List_getD cs i (<| name := ""; fields := []; idx := [] |> : CtorSpec)) (j + i))
    (COUNT_LIST (LENGTH cs))) = IndSpec_ctxFrom TT cs j
Proof
  gen_tac >> Induct >- simp[COUNT_LIST_def, IndSpec_ctxFrom_def] >>
  rpt gen_tac >>
  first_x_assum (mp_tac o Q.SPEC `j + 1`) >>
  simp[COUNT_LIST_def, IndSpec_ctxFrom_def, MAP_MAP_o, combinTheory.o_DEF,
       List_getD_def, oEL_def, Option_getD_def, GSYM ADD_SUC, ADD_CLAUSES, GSYM ADD1] >>
  disch_then (SUBST1_TAC o SYM) >> AP_TERM_TAC >>
  irule MAP_CONG >> simp[] >> metis_tac[ADD_COMM]
QED

(* Lean: Fragment.IndSpec.length_ctxFrom  NestRead.lean:618 *)
Theorem IndSpec_length_ctxFrom:
  !TT cs j. LENGTH (IndSpec_ctxFrom TT cs j) = LENGTH cs
Proof
  gen_tac >> Induct >> simp[IndSpec_ctxFrom_def]
QED

(* Lean: Fragment.IndSpec.minorsCtxN_eq  NestRead.lean:623 *)
Theorem IndSpec_minorsCtxN_eq:
  !SS. (IndSpec_minorsCtxN SS) = IndSpec_ctxFrom (IndSpec_minorTyN SS) SS.toIndBase.ctors 0
Proof
  simp[IndSpec_minorsCtxN_def, IndSpec_n_def, GSYM IndSpec_ctxFrom_eq]
QED

(* Lean: Fragment.IndSpec.minorsCtxK_eq  NestRead.lean:627 *)
Theorem IndSpec_minorsCtxK_eq:
  !SS N. (IndSpec_minorsCtxK SS N) = IndSpec_ctxFrom (IndSpec_minorTyK SS N) N.K.ctors 0
Proof
  simp[IndSpec_minorsCtxK_def, NestInfo_nK_def, GSYM IndSpec_ctxFrom_eq]
QED

(* Lean: Fragment.IndSpec.length_minorsCtxN  NestRead.lean:631 *)
Theorem IndSpec_length_minorsCtxN:
  !SS. LENGTH (IndSpec_minorsCtxN SS) = IndSpec_n SS
Proof
  simp[IndSpec_minorsCtxN_eq, IndSpec_length_ctxFrom, IndSpec_n_def]
QED

(* Lean: Fragment.IndSpec.length_minorsCtxK  NestRead.lean:634 *)
Theorem IndSpec_length_minorsCtxK:
  !SS N. LENGTH (IndSpec_minorsCtxK SS N) = NestInfo_nK N
Proof
  simp[IndSpec_minorsCtxK_eq, IndSpec_length_ctxFrom, NestInfo_nK_def]
QED

(* Lean: Fragment.IndSpec.length_extrasN  NestRead.lean:637 *)
Theorem IndSpec_length_extrasN:
  !SS N. LENGTH (IndSpec_extrasN SS N) = IndSpec_oN SS N
Proof
  simp[IndSpec_extrasN_def, IndSpec_length_minorsCtxK, IndSpec_length_minorsCtxN,
       IndSpec_oN_def] >> intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.length_recCtxN  NestRead.lean:642 *)
Theorem IndSpec_length_recCtxN:
  !SS N. LENGTH (IndSpec_recCtxN SS N) = 1 + IndSpec_nI SS + IndSpec_oN SS N + IndSpec_nP SS
Proof
  simp[IndSpec_recCtxN_def, IndSpec_length_indicesAt, IndSpec_length_extrasN,
       IndSpec_nP_def] >> intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.length_rec1Ctx  NestRead.lean:646 *)
Theorem IndSpec_length_rec1Ctx:
  !SS N. LENGTH (IndSpec_rec1Ctx SS N) = 1 + IndSpec_oN SS N + IndSpec_nP SS
Proof
  simp[IndSpec_rec1Ctx_def, IndSpec_length_extrasN, IndSpec_nP_def] >>
  intLib.ARITH_TAC
QED

Triviality FitsVals_ctxFrom_split:
  IndLib L /\ FitsVals L M phi E (IndSpec_ctxFrom TT (c::cs) j) minsI ==>
  ?vs v. minsI = vs ++ [v] /\ LENGTH vs = LENGTH cs /\
    FitsVals L M phi E [TT c j] [v] /\
    FitsVals L M phi (cons v E) (IndSpec_ctxFrom TT cs (j + 1)) vs
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  drule_then drule FitsVals_length >> simp[IndSpec_length_ctxFrom] >>
  disch_tac >> Cases_on `minsI` using SNOC_CASES >> fs[SNOC_APPEND] >>
  rename1 `FitsVals L M phi E (IndSpec_ctxFrom TT (c::cs) j) (vs ++ [v])` >>
  `LENGTH vs = LENGTH (IndSpec_ctxFrom TT cs (j + 1))` by simp[IndSpec_length_ctxFrom] >>
  fs[IndSpec_ctxFrom_def, FitsVals_append, consList_def]
QED

(* Lean: Fragment.IndSpec.fits_ctxFrom  NestRead.lean:650 *)
Theorem IndSpec_fits_ctxFrom:
  !(L : 'V lib) M' phi' TT cs j E minsI. IndLib L ==>
  FitsVals L M' phi' E (IndSpec_ctxFrom TT cs j) minsI ==>
  !i c. oEL i cs = SOME c ==>
  L.Mem (List_getD minsI (LENGTH cs - 1 - i) L.pt)
    (interp L M' phi' (consList (DROP (LENGTH cs - i) minsI) E) (TT c (j + i)))
Proof
  ntac 4 gen_tac >> Induct >- simp[oEL_def] >>
  rpt gen_tac >> ntac 2 strip_tac >> rpt gen_tac >> strip_tac >>
  `?vs v. minsI = vs ++ [v] /\ LENGTH vs = LENGTH cs /\
      FitsVals L M' phi' E [TT h j] [v] /\
      FitsVals L M' phi' (cons v E) (IndSpec_ctxFrom TT cs (j + 1)) vs`
    by metis_tac[FitsVals_ctxFrom_split] >>
  gvs[] >> Cases_on `i` >> fs[oEL_def]
  >- (`DROP (SUC (LENGTH cs)) (vs ++ [v]) = []` by
        (irule DROP_LENGTH_TOO_LONG >> simp[GSYM ADD1]) >>
      pop_assum SUBST1_TAC >> gvs[FitsVals_def, consList_def, List_getD_def, Option_getD_def,
         oEL_THM, EL_APPEND_EQN]) >>
  `n < LENGTH cs` by fs[oEL_THM, AllCaseEqs()] >>
  `LENGTH cs - SUC n < LENGTH vs` by
    (fs[] >> irule SUB_LESS >> simp[LT_SUC_LE]) >>
  `LENGTH cs - n <= LENGTH vs` by fs[SUB_LESS_EQ] >>
  last_x_assum (qspecl_then [`j + 1`, `cons v E`, `vs`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`n`, `c`] mp_tac) >>
  simp[DROP_APPEND1, consList_append, consList_def, List_getD_def,
       oEL_THM, EL_APPEND_EQN, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: Fragment.IndSpec.wd_ctxFrom  NestRead.lean:690 *)
Theorem IndSpec_wd_ctxFrom:
  !(L : 'V lib) M' phi' TT cs j E minsI. IndLib L ==>
  CtxWD L M' phi' E (IndSpec_ctxFrom TT cs j) ==>
  FitsVals L M' phi' E (IndSpec_ctxFrom TT cs j) minsI ==>
  !i c. oEL i cs = SOME c ==>
  WellDenoted L M' phi' (consList (DROP (LENGTH cs - i) minsI) E) (TT c (j + i)) /\
  SetLib_IsTy L (interp L M' phi' (consList (DROP (LENGTH cs - i) minsI) E) (TT c (j + i)))
Proof
  ntac 4 gen_tac >> Induct >- simp[oEL_def] >>
  rpt gen_tac >> ntac 3 strip_tac >> rpt gen_tac >> strip_tac >>
  `?vs v. minsI = vs ++ [v] /\ LENGTH vs = LENGTH cs /\
      FitsVals L M' phi' E [TT h j] [v] /\
      FitsVals L M' phi' (cons v E) (IndSpec_ctxFrom TT cs (j + 1)) vs`
    by metis_tac[FitsVals_ctxFrom_split] >>
  fs[IndSpec_ctxFrom_def] >>
  drule_then (drule_then strip_assume_tac) IndSpec_CtxWD_append' >>
  gvs[] >> Cases_on `i` >> fs[oEL_def]
  >- (`DROP (SUC (LENGTH cs)) (vs ++ [v]) = []` by
        (irule DROP_LENGTH_TOO_LONG >> simp[GSYM ADD1]) >>
      pop_assum SUBST1_TAC >> gvs[consList_def, CtxWD_def, FitsVals_def] >>
      qpat_x_assum `!vs. FitsVals _ _ _ _ [] vs ==> _`
        (mp_tac o Q.SPEC `[]`) >> simp[consList_def, FitsVals_def]) >>
  `CtxWD L M' phi' (cons v E) (IndSpec_ctxFrom TT cs (j + 1))` by
    (qpat_x_assum `!ws. FitsVals _ _ _ _ _ ws ==> _`
       (mp_tac o Q.SPEC `[v]`) >> simp[consList_def]) >>
  `LENGTH cs - n <= LENGTH vs` by fs[SUB_LESS_EQ] >>
  last_x_assum (qspecl_then [`j + 1`, `cons v E`, `vs`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`n`, `c`] mp_tac) >>
  simp[DROP_APPEND1, consList_append, consList_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: Fragment.IndSpec.ihCtxAt_eq  NestRead.lean:728 *)
Theorem IndSpec_ihCtxAt_eq:
  !c oo. IndSpec_ihCtxAt c oo = IndSpec_ihCtxAux (LENGTH c.fields) oo (CtorSpec_recFields c) 0
Proof
  rpt gen_tac >> rewrite_tac[Once (GSYM IndSpec_ihCtxAux_eq)] >>
  simp[IndSpec_ihCtxAt_def]
QED
