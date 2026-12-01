Theory Frag_Read_6
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5

Theorem read6_setlib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem read6_consList_getD[local]:
  i < LENGTH xs ==> consList xs rho i = List_getD xs i d
Proof
  simp[consList_lt, List_getD_def, oEL_THM, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.Reader₂.read_concl  Read.lean:1226 *)
Theorem IndSpec_Reader2_read_concl:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==> Env_findQ env SS.toIndBase.name
    = NONE ==> oEL j SS.toIndBase.ctors = SOME c ==> LENGTH ihsE = nIh ==> LENGTH fs = (LENGTH c.fields) ==> LENGTH
    os = oo ==> 0 < oo ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps)
    ps c.fields fs ==> (!k f. oEL ((LENGTH c.fields) - 1 - k) c.fields = SOME f ==> k < (LENGTH c.fields) ==>
    IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f) ==>
  interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (Expr_mkAppN (Expr_bvar (nIh +
    (LENGTH c.fields) + oo - 1)) (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) nIh oo 0) c.idx ++
    [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS)) (Expr_varsAt (nIh + (LENGTH c.fields) + oo) (IndSpec_nP SS)
    ++ Expr_varsAt nIh (LENGTH c.fields))])) = appList L (List_getD os (oo - 1) L.pt) (REVERSE (IndSpec_idxVals L
    SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++ [IndSpec_ctorVal L SS (MAP phi
    SS.toIndBase.lparams) j fs])
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[read6_setlib] >>
  qpat_x_assum `SetLib L` (fn th => assume_tac th >> ONCE_REWRITE_TAC[MATCH_MP interp_mkAppN_appList th]) >>
  MK_COMB_TAC
  >- (AP_TERM_TAC >> REWRITE_TAC[interp_def] >>
      `nIh + LENGTH c.fields + oo - 1 = ((oo - 1) + LENGTH fs) + LENGTH ihsE` by decide_tac >>
      qpat_x_assum `_ = ((oo - 1) + LENGTH fs) + LENGTH ihsE`
        (fn th => PURE_REWRITE_TAC[th, consList_ge]) >>
      irule read6_consList_getD >> decide_tac) >>
  irule IndSpec_Reader2_read_concl_args >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Reader₂.read_concl_minor  Read.lean:1252 *)
Theorem IndSpec_Reader2_read_concl_minor:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==> Env_findQ env SS.toIndBase.name
    = NONE ==> oEL j SS.toIndBase.ctors = SOME c ==> LENGTH ihsE = nIh ==> LENGTH fs = (LENGTH c.fields) ==> LENGTH
    os = j + 1 ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps)
    ps c.fields fs ==> (!k f. oEL ((LENGTH c.fields) - 1 - k) c.fields = SOME f ==> k < (LENGTH c.fields) ==>
    IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f) ==>
  interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (Expr_mkAppN (Expr_bvar (nIh +
    (LENGTH c.fields) + j)) (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) nIh (j + 1) 0) c.idx ++
    [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS)) (Expr_varsAt (nIh + (LENGTH c.fields) + j + 1) (IndSpec_nP
    SS) ++ Expr_varsAt nIh (LENGTH c.fields))])) = appList L (List_getD os j L.pt) (REVERSE (IndSpec_idxVals L SS M
    (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++ [IndSpec_ctorVal L SS (MAP phi
    SS.toIndBase.lparams) j fs])
Proof
  rpt strip_tac >>
  `0 < j + 1` by decide_tac >>
  irule (SIMP_RULE (srw_ss()) [ADD_ASSOC] (Q.INST [`oo` |-> `j + 1`] IndSpec_Reader2_read_concl)) >>
  simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Reader₂.minorOk  Read.lean:1275 *)
Theorem IndSpec_Reader2_minorOk:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==> SS.nest = NONE ==> Env_findQ
    env SS.toIndBase.name = NONE ==> oEL j SS.toIndBase.ctors = SOME c ==>
  LENGTH minsE = j ==> LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
    (base L) SS.toIndBase.params ps ==>
  CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) ==>
  L.Mem mj (interp L M' phi' (consList minsE (cons m (consList ps rho))) (IndSpec_minorTy SS c j)) ==>
  WellDenoted L M' phi' (consList minsE (cons m (consList ps rho))) (IndSpec_minorTy SS c j) ==>
  IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps)
    ps c.fields fs ==> ListRel (IndSpec_IhTyped L SS M (MAP phi SS.toIndBase.lparams) ps m fs) (CtorSpec_recFields
    c) ihs ==>
  L.Mem (appList L mj (REVERSE fs ++ ihs)) (appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi
    SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++ [IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams)
    j fs])) /\ SpineOk L mj (REVERSE fs ++ ihs)
Proof
  rpt (DISCH_THEN STRIP_ASSUME_TAC) >>
  `SetLib L` by metis_tac[read6_setlib] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi'` by fs[IndSpec_Reader2_def] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    (fs[IndSpec_Scoped_def] >> metis_tac[]) >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of_plain] >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH ihs = LENGTH (CtorSpec_recFields c)` by metis_tac[IndSpec_ListRel_length'] >>
  `LENGTH (minsE ++ [m]) = j + 1` by simp[] >>
  `List_getD (minsE ++ [m]) j L.pt = m` by metis_tac[IndSpec_getD_append_length] >>
  `consList (minsE ++ [m]) (consList ps rho) = consList minsE (cons m (consList ps rho))` by
    simp[consList_append, consList_def] >>
  `FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs /\
   (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
          IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f)` by
    (drule_all IndSpec_Reader_fits_fieldCtx >> strip_tac >> fs[]) >>
  `FitsVals L M' phi' (consList minsE (cons m (consList ps rho))) (IndSpec_fieldCtxAt SS c (j + 1)) fs` by
    (qpat_x_assum `consList (minsE ++ [m]) _ = _`
       (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     simp[IndSpec_fieldCtxAt_def, FitsVals_liftCtx_liftN]) >>
  `FitsVals L M' phi' (consList fs (consList minsE (cons m (consList ps rho)))) (IndSpec_ihCtx c j) (REVERSE ihs)` by
    (qpat_x_assum `consList (minsE ++ [m]) _ = _`
       (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     simp[IndSpec_ihCtx_eq] >>
     `!kf. MEM kf (CtorSpec_recFields c) ==> MEM kf (CtorSpec_recFields c)` by simp[] >>
     mp_tac (Q.INST [`ihsE` |-> `[]`, `l` |-> `0`, `oo` |-> `j + 1`, `os` |-> `minsE ++ [m]`,
                    `ll` |-> `CtorSpec_recFields c`, `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_fits_ihCtxAux) >> simp[consList_def]) >>
  `LENGTH (REVERSE ihs) = LENGTH (IndSpec_ihCtx c j)` by simp[IndSpec_ihCtx_eq, IndSpec_length_ihCtxAux] >>
  `FitsVals L M' phi' (consList minsE (cons m (consList ps rho)))
     (IndSpec_ihCtx c j ++ IndSpec_fieldCtxAt SS c (j + 1)) (REVERSE ihs ++ fs)` by simp[FitsVals_append] >>
  fs[IndSpec_minorTy_def, interp_mkPis, WellDenoted_mkPis] >>
  conj_tac
  >- (drule_all appList_mem_of_piCtx >> simp[REVERSE_APPEND, consList_append] >>
      `interp L M' phi' (consList (REVERSE ihs) (consList fs (consList (minsE ++ [m]) (consList ps rho))))
         (Expr_mkAppN (Expr_bvar (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + j))
           (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) (LENGTH (CtorSpec_recFields c)) (j + 1) 0) c.idx ++
            [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
              (Expr_varsAt (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + j + 1) (IndSpec_nP SS) ++
               Expr_varsAt (LENGTH (CtorSpec_recFields c)) (LENGTH c.fields))])) =
        appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++
          [IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j fs])` by
        (mp_tac (Q.INST [`ihsE` |-> `REVERSE ihs`, `os` |-> `minsE ++ [m]`,
                         `nIh` |-> `LENGTH (CtorSpec_recFields c)`] IndSpec_Reader2_read_concl_minor) >> simp[]) >>
      qpat_x_assum `consList (minsE ++ [m]) _ = _`
        (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >> fs[]) >>
  `CtxTy L M' phi' (consList minsE (cons m (consList ps rho)))
     (IndSpec_ihCtx c j ++ IndSpec_fieldCtxAt SS c (j + 1))` by metis_tac[CtxWD_ty] >>
  drule_all spineOk_of_piCtx >> simp[REVERSE_APPEND]
QED

(* Lean: Fragment.IndSpec.length_minorsFrom  Read.lean:1352 *)
Theorem IndSpec_length_minorsFrom:
  LENGTH (IndSpec_minorsFrom SS cs j) = LENGTH cs
Proof
  qid_spec_tac `j` >> Induct_on `cs` >> simp[IndSpec_minorsFrom_def]
QED

(* Lean: Fragment.IndSpec.length_minorsCtx  Read.lean:1356 *)
Theorem IndSpec_length_minorsCtx:
  LENGTH (IndSpec_minorsCtx SS) = IndSpec_n SS
Proof
  simp[IndSpec_minorsCtx_eq, IndSpec_length_minorsFrom, IndSpec_n_def]
QED

(* Lean: Fragment.IndSpec.length_indicesAt  Read.lean:1359 *)
Theorem IndSpec_length_indicesAt:
  LENGTH (IndSpec_indicesAt SS oo) = IndSpec_nI SS
Proof
  simp[IndSpec_indicesAt_def, Expr_length_liftCtx, IndSpec_nI_def]
QED

Theorem read6_getD_append_left[local]:
  i < LENGTH xs ==> List_getD (xs ++ ys) i d = List_getD xs i d
Proof
  simp[List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

Theorem read6_minors_split[local]:
  IndLib L ==> FitsVals L MM ph EE (IndSpec_minorsFrom SS (d :: ds) j) vs ==>
  ?us v. vs = us ++ [v] /\ LENGTH us = LENGTH ds /\
    FitsVals L MM ph EE [IndSpec_minorTy SS d j] [v] /\
    FitsVals L MM ph (cons v EE) (IndSpec_minorsFrom SS ds (j + 1)) us
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[read6_setlib] >>
  `LENGTH vs = LENGTH ds + 1` by
    (drule_all FitsVals_length >> simp[IndSpec_minorsFrom_def, IndSpec_length_minorsFrom]) >>
  qspec_then `vs` strip_assume_tac SNOC_CASES >> gvs[SNOC_APPEND] >>
  simp[GSYM PULL_EXISTS] >>
  rename1 `LENGTH us = LENGTH ds` >>
  rename1 `FitsVals _ _ _ _ _ (us ++ [v])` >>
  `LENGTH us = LENGTH (IndSpec_minorsFrom SS ds (j + 1))` by simp[IndSpec_length_minorsFrom] >>
  fs[IndSpec_minorsFrom_def, FitsVals_append, consList_def]
QED

(* Lean: Fragment.IndSpec.fits_minorsFrom  Read.lean:1362 *)
Theorem IndSpec_fits_minorsFrom:
  IndLib L ==> FitsVals L M' phi' EE (IndSpec_minorsFrom SS cs j) minsI ==> oEL i cs = SOME c ==>
  L.Mem (List_getD minsI (LENGTH cs - 1 - i) L.pt) (interp L M' phi' (consList (DROP (LENGTH cs - i) minsI) EE)
    (IndSpec_minorTy SS c (j + i)))
Proof
  strip_tac >>
  qid_spec_tac `c` >> qid_spec_tac `i` >> qid_spec_tac `minsI` >>
  qid_spec_tac `EE` >> qid_spec_tac `j` >> Induct_on `cs` >>
  simp[oEL_def] >> rpt gen_tac >> strip_tac >>
  `?us v. minsI = us ++ [v] /\ LENGTH us = LENGTH cs /\
     FitsVals L M' phi' EE [IndSpec_minorTy SS h j] [v] /\
     FitsVals L M' phi' (cons v EE) (IndSpec_minorsFrom SS cs (j + 1)) us` by
    (irule read6_minors_split >> simp[]) >>
  pop_assum strip_assume_tac >> qpat_x_assum `minsI = _` SUBST_ALL_TAC >>
  Cases_on `i` >> fs[oEL_def] >> strip_tac
  >- (gvs[FitsVals_def, consList_def] >>
      qpat_x_assum `LENGTH us = LENGTH cs` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
      simp[GSYM ADD1, DROP_APPEND2, consList_def, IndSpec_getD_append_length]) >>
  `n < LENGTH cs` by fs[oEL_EQ_EL] >>
  `LENGTH cs - SUC n < LENGTH cs /\ LENGTH cs - n <= LENGTH cs` by decide_tac >>
  `j + SUC n = j + 1 + n` by decide_tac >>
  first_x_assum (qspecl_then [`j + 1`, `cons v EE`, `us`, `n`, `c`] mp_tac) >>
  simp[DROP_APPEND1, read6_getD_append_left, consList_append, consList_def, ADD1]
QED

(* Lean: Fragment.IndSpec.wd_minorsFrom  Read.lean:1401 *)
Theorem IndSpec_wd_minorsFrom:
  IndLib L ==> CtxWD L M' phi' EE (IndSpec_minorsFrom SS cs j) ==> FitsVals L M' phi' EE (IndSpec_minorsFrom SS cs
    j) minsI ==> oEL i cs = SOME c ==>
  WellDenoted L M' phi' (consList (DROP (LENGTH cs - i) minsI) EE) (IndSpec_minorTy SS c (j + i)) /\
  SetLib_IsTy L (interp L M' phi' (consList (DROP (LENGTH cs - i) minsI) EE) (IndSpec_minorTy SS c (j + i)))
Proof
  strip_tac >>
  qid_spec_tac `c` >> qid_spec_tac `i` >> qid_spec_tac `minsI` >>
  qid_spec_tac `EE` >> qid_spec_tac `j` >> Induct_on `cs` >>
  simp[oEL_def] >> rpt gen_tac >> strip_tac >>
  strip_tac >> `?us v. minsI = us ++ [v] /\ LENGTH us = LENGTH cs /\
     FitsVals L M' phi' EE [IndSpec_minorTy SS h j] [v] /\
     FitsVals L M' phi' (cons v EE) (IndSpec_minorsFrom SS cs (j + 1)) us` by
    (irule read6_minors_split >> simp[]) >>
  pop_assum strip_assume_tac >> qpat_x_assum `minsI = _` SUBST_ALL_TAC >>
  fs[IndSpec_minorsFrom_def] >>
  drule_all_then strip_assume_tac IndSpec_CtxWD_append' >>
  Cases_on `i` >> fs[oEL_def] >> strip_tac
  >- (gvs[CtxWD_def, FitsVals_def, consList_def] >>
      qpat_x_assum `LENGTH us = LENGTH cs` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
      qpat_x_assum `!vs. FitsVals _ _ _ _ [] vs ==> _` (qspec_then `[]` mp_tac) >>
      simp[GSYM ADD1, DROP_APPEND2, consList_def, FitsVals_def]) >>
  `CtxWD L M' phi' (cons v EE) (IndSpec_minorsFrom SS cs (j + 1))` by
    (qpat_x_assum `!ws. FitsVals _ _ _ _ [_] ws ==> _` (qspec_then `[v]` mp_tac) >>
     simp[consList_def, FitsVals_def]) >>
  `j + SUC n = j + 1 + n` by decide_tac >>
  first_x_assum (qspecl_then [`j + 1`, `cons v EE`, `us`, `n`, `c`] mp_tac) >>
  simp[DROP_APPEND1, consList_append, consList_def]
QED

(* Lean: Fragment.IndSpec.recCtx  Read.lean:1438 *)
Definition IndSpec_recCtx_def:
  IndSpec_recCtx SS = IndSpec_famVars SS (IndSpec_n SS + 1) :: (IndSpec_indicesAt SS (IndSpec_n SS + 1) ++
    IndSpec_minorsCtx SS ++ [IndSpec_motiveTy SS] ++ SS.toIndBase.params)
End

(* Lean: Fragment.IndSpec.recType_eq  Read.lean:1442 *)
Theorem IndSpec_recType_eq:
  IndSpec_recType SS = Expr_mkPis (IndSpec_recCtx SS) (Expr_mkAppN (Expr_bvar (1 + IndSpec_nI SS + IndSpec_n SS))
    (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0]))
Proof
  simp[IndSpec_recType_def, IndSpec_recCtx_def]
QED

(* Lean: Fragment.IndSpec.length_recCtx  Read.lean:1445 *)
Theorem IndSpec_length_recCtx:
  LENGTH (IndSpec_recCtx SS) = 1 + IndSpec_nI SS + IndSpec_n SS + 1 + IndSpec_nP SS
Proof
  simp[IndSpec_recCtx_def, IndSpec_length_indicesAt, IndSpec_length_minorsCtx,
       GSYM IndSpec_nP_def] >> decide_tac
QED
