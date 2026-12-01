Theory Frag_Read_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2

Triviality read3_setlib:
  IndLib L ==> SetLib L
Proof
  disch_then (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[UnivLib_def] o
              CONJUNCT1 o REWRITE_RULE[IndLib_def])
QED

(* Lean: Fragment.IndSpec.Reader.famAt_wd  Read.lean:482 *)
Theorem IndSpec_Reader_famAt_wd:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> readEnv (IndSpec_nP SS)
    (shiftE oo 0 rho'') = ps ==> LENGTH es = IndSpec_nI SS ==>
  WellDenoted L M' phi' rho'' (IndSpec_famAt SS oo es) ==>
  interp L M' phi' rho'' (IndSpec_famAt SS oo es) <> L.pt ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ FitsVals L M
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (REVERSE (MAP (interp L M'
    phi' rho'') es)) /\
  interp L M' phi' rho'' (IndSpec_famAt SS oo es) = FF (MAP phi SS.toIndBase.lparams) ps (REVERSE (MAP (interp L M'
    phi' rho'') es))
Proof
  rpt (gen_tac ORELSE disch_tac) >> imp_res_tac read3_setlib >>
  `interp L M' phi' rho'' (Expr_const SS.toIndBase.name (IndSpec_lvls SS)) =
   lamCtx L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)
    (\r. FF (MAP phi SS.toIndBase.lparams) (readEnv (IndSpec_nP SS) (shiftE (IndSpec_nI SS) 0 r))
        (readEnv (IndSpec_nI SS) r))` by
    (simp[interp_const, IndSpec_Reader_lvls_map] >>
     imp_res_tac IndSpec_Reader_lvls_map >> simp[] >>
     `M' SS.toIndBase.name (MAP phi SS.toIndBase.lparams) =
      IndSpec_famSetF L SS M (MAP phi SS.toIndBase.lparams) FF` by
       fs[IndSpec_Reader_def] >>
     metis_tac[IndSpec_Reader_famSet_eq]) >>
  `LENGTH (Expr_varsAt oo (IndSpec_nP SS) ++ es) = LENGTH (SS.toIndBase.indices ++ SS.toIndBase.params)` by
    fs[Expr_varsAt_def, LENGTH_COUNT_LIST, IndSpec_nI_def, IndSpec_nP_def, AC ADD_ASSOC ADD_COMM] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [IndSpec_famAt_def]) >>
  pure_rewrite_tac[IndSpec_famAt_def] >> drule_all appList_of_wd >>
  simp[MAP_APPEND, interp_varsAt, REVERSE_APPEND] >> strip_tac >>
  `LENGTH (REVERSE (MAP (interp L M' phi' rho'') es)) = LENGTH SS.toIndBase.indices` by
    fs[IndSpec_nI_def] >>
  drule_then (fn th => fs[th]) FitsVals_append >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  `shiftE (IndSpec_nI SS) 0 (consList (REVERSE (MAP (interp L M' phi' rho'') es)) (consList ps (base L))) =
    consList ps (base L)` by metis_tac[shiftE_consList, LENGTH_REVERSE, LENGTH_MAP] >>
  conj_tac >- metis_tac[IndSpec_Reader_fits_params] >>
  conj_tac >- metis_tac[IndSpec_Reader_fits_indices, envP_def] >>
  fs[consList_append, readEnv_consList]
QED

(* Lean: Fragment.IndSpec.IdxFitAt  Read.lean:518 *)
Definition IndSpec_IdxFitAt_def:
  (IndSpec_IdxFitAt L SS M phi ps vs (Field_ordinary AA) <=> T) /\
  (IndSpec_IdxFitAt L SS M phi ps vs (Field_reflexive tele es) <=>
    !ys. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList vs (envP L ps)) tele ys ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_idxVals
      L SS M (MAP phi SS.toIndBase.lparams) (consList ys (consList vs (envP L ps))) es)) /\
  (IndSpec_IdxFitAt L SS M phi ps vs Field_container <=>
    case SS.nest of NONE => T | SOME N => FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
      SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps))
End

(* Lean: Fragment.IndSpec.Reader.idxVals_eq  Read.lean:535 *)
Theorem IndSpec_Reader_idxVals_eq:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams
    k e) ==> k <= LENGTH vs + LENGTH ps ==>
  REVERSE (MAP (interp L M' phi' (consList vs (consList ps rho))) es) = IndSpec_idxVals L SS M (MAP phi
    SS.toIndBase.lparams) (consList vs (envP L ps)) es
Proof
  rpt strip_tac >> simp[IndSpec_idxVals_def] >>
  irule MAP_CONG >> simp[] >>
  metis_tac[IndSpec_Reader_read]
QED

(* Lean: Fragment.IndSpec.Reader.agree_tele  Read.lean:545 *)
Theorem IndSpec_Reader_agree_tele:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> (!t TT. oEL t tele = SOME TT ==> Expr_Scoped env
    SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT) ==> LENGTH vs = k ==> LENGTH ps =
    IndSpec_nP SS ==>
  CtxAgree L M' M phi' (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList vs (consList ps rho)) (consList vs
    (envP L ps)) tele
Proof
  rpt strip_tac >> simp[CtxAgree_def] >> rpt strip_tac >>
  imp_res_tac read3_setlib >> imp_res_tac FitsVals_length >>
  rename1 `FitsVals L M' phi' (consList vs (consList ps rho)) (DROP (i + 1) tele) ys` >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [GSYM consList_append])) >>
  irule IndSpec_Reader_read >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`FF`,`env`,`IndSpec_nP SS + k + (LENGTH tele - 1 - i)`] >>
  simp[LENGTH_DROP] >> decide_tac
QED

(* Lean: Fragment.IndSpec.sep_true  Read.lean:560 *)
Theorem IndSpec_sep_true:
  IndLib L ==> (P : bool) ==> L.sep AA (\x. P) = AA
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[read3_setlib] >>
  fs[SetLib_def]
QED

(* Lean: Fragment.IndSpec.Reader.lsK_eq  Read.lean:564 *)
Theorem IndSpec_Reader_lsK_eq:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> SS.nest = SOME N ==> MAP
    (Level_eval phi') N.lsK = IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N
Proof
  rpt strip_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  `!l. MEM l N.lsK ==> Level_paramsIn SS.toIndBase.lparams l` by
    fs[IndSpec_NestScoped_def] >>
  simp[IndSpec_lsK_def] >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  sym_tac >> irule Level_eval_congr >> qexists_tac `SS.toIndBase.lparams` >>
  metis_tac[IndSpec_Reader_val_psi]
QED

(* Lean: Fragment.IndSpec.Reader.classTy_fit  Read.lean:574 *)
Theorem IndSpec_Reader_classTy_fit:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> SS.nest = SOME N ==> LENGTH
    vs = k ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP
    phi SS.toIndBase.lparams) N ps) ==>
  interp L M' phi' (consList vs (consList ps rho)) (IndSpec_classTy SS N k) =
  IndSpec_classSet L SS M (MAP phi SS.toIndBase.lparams) N ps (FF (MAP phi SS.toIndBase.lparams) ps
    (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps))
Proof
  rpt strip_tac >> imp_res_tac read3_setlib >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  `IS_SOME (Env_findQ env N.K.name) /\
   (!e. MEM e N.args ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e) /\
   (!e. MEM e N.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e)` by
    fs[IndSpec_NestScoped_def] >>
  `shiftE k 0 (consList vs (consList ps rho)) = consList ps rho` by
    metis_tac[shiftE_consList] >>
  `!e. Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e ==>
    interp L M' phi' (consList vs (consList ps rho)) (Expr_liftN k e 0) =
    interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) e` by
    (rpt strip_tac >> simp[interp_liftN] >>
     `interp L M' phi' (consList [] (consList ps rho)) e =
      interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList [] (envP L ps)) e`
       suffices_by simp[consList_def] >>
     irule IndSpec_Reader_read >> simp[] >>
     qexistsl_tac [`FF`,`env`,`IndSpec_nP SS`] >> simp[]) >>
  `REVERSE (MAP (interp L M' phi' (consList vs (consList ps rho))) (MAP (\e. Expr_liftN k e 0) N.idx)) =
    IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps` by
    (simp[IndSpec_memberIdx_def, IndSpec_idxVals_def, MAP_MAP_o, o_DEF] >>
     irule MAP_CONG >> simp[]) >>
  `readEnv (IndSpec_nP SS) (shiftE k 0 (consList vs (consList ps rho))) = ps` by
    simp[readEnv_consList] >>
  drule_all IndSpec_Reader_famAt_fit >> strip_tac >>
  drule_all IndSpec_Reader_admAt >> strip_tac >>
  drule_all IndSpec_Reader_lsK_eq >> strip_tac >>
  `!ls. M' N.K.name ls = M N.K.name ls` by fs[IndSpec_Reader_def, AgreeOn_def] >>
  simp[IndSpec_classTy_def, IndSpec_classSet_def, IndSpec_classArgs_def, IndSpec_classArgsV_def,
       interp_mkAppN_appList, interp_const, MAP_APPEND, MAP_MAP_o, o_DEF] >>
  `!e. MEM e (TAKE N.p N.args) \/ MEM e (DROP N.p N.args) ==> MEM e N.args` by
    metis_tac[MEM_TAKE, MEM_DROP_IMP] >>
  `MAP (\e. interp L M' phi' (consList vs (consList ps rho)) (Expr_liftN k e 0)) (TAKE N.p N.args) =
   MAP (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)) (TAKE N.p N.args)` by
    (irule MAP_CONG >> simp[]) >>
  `MAP (\e. interp L M' phi' (consList vs (consList ps rho)) (Expr_liftN k e 0)) (DROP N.p N.args) =
   MAP (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)) (DROP N.p N.args)` by
    (irule MAP_CONG >> simp[]) >>
  simp[]
QED

Triviality read3_readEnv_append:
  LENGTH vs = k ==> LENGTH ys = LENGTH tele ==> LENGTH ps = IndSpec_nP SS ==>
  readEnv (IndSpec_nP SS) (shiftE (k + LENGTH tele) 0
    (consList ys (consList vs (consList ps rho)))) = ps
Proof
  rpt strip_tac >>
  qspecl_then [`ys`,`vs`,`consList ps rho`] (once_rewrite_tac o single o SYM) consList_append >>
  `k + LENGTH tele = LENGTH (ys ++ vs)` by simp[ADD_COMM] >>
  pop_assum (once_rewrite_tac o single) >> simp[shiftE_consList, readEnv_consList]
QED

Triviality read3_idxVals_append:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams (k + (IndSpec_nP SS + LENGTH tele)) e) ==>
  LENGTH vs = k ==> LENGTH ys = LENGTH tele ==> LENGTH ps = IndSpec_nP SS ==>
  REVERSE (MAP (interp L M' phi' (consList ys (consList vs (consList ps rho)))) es) =
    IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList ys (consList vs (envP L ps))) es
Proof
  rpt strip_tac >>
  qspecl_then [`ys`,`vs`,`consList ps rho`] (once_rewrite_tac o single o SYM) consList_append >>
  qspecl_then [`ys`,`vs`,`envP L ps`] (once_rewrite_tac o single o SYM) consList_append >>
  `k + (IndSpec_nP SS + LENGTH tele) <= LENGTH (ys ++ vs) + LENGTH ps` by simp[AC ADD_ASSOC ADD_COMM] >>
  metis_tac[IndSpec_Reader_idxVals_eq]
QED

(* Lean: Fragment.IndSpec.Reader.fieldDom_fit  Read.lean:617 *)
Theorem IndSpec_Reader_fieldDom_fit:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> IndSpec_fieldScoped SS env k
    f ==> LENGTH vs = k ==> LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  IndSpec_IdxFitAt L SS M phi ps vs f ==> interp L M' phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS k
    f) = IndSpec_fieldSet L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps vs f
Proof
  rpt strip_tac >> imp_res_tac read3_setlib >> Cases_on `f` >-
    (fs[IndSpec_fieldScoped_def, IndSpec_fieldDom_def, IndSpec_fieldSet_def] >>
     `k + IndSpec_nP SS <= LENGTH vs + LENGTH ps` by simp[] >>
     metis_tac[IndSpec_Reader_read]) >-
    (rename1 `IndSpec_fieldScoped SS env k (Field_reflexive tele es)` >>
     fs[IndSpec_fieldDom_def, IndSpec_fieldSet_def, interp_mkPis, IndSpec_fieldScoped_def, IndSpec_IdxFitAt_def] >>
     `CtxAgree L M' M phi' (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
        (consList vs (consList ps rho)) (consList vs (envP L ps)) tele` by
       (irule IndSpec_Reader_agree_tele >> simp[AC ADD_ASSOC ADD_COMM] >>
        qexistsl_tac [`FF`,`env`] >> fs[AC ADD_ASSOC ADD_COMM]) >>
     irule piCtx_congr2 >> simp[] >> rpt strip_tac >>
     rename1 `FitsVals L M' phi' (consList vs (consList ps rho)) tele ys` >>
     `LENGTH ys = LENGTH tele` by metis_tac[FitsVals_length] >>
     `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList vs (envP L ps)) tele ys` by
       metis_tac[FitsVals_congr2] >>
     `readEnv (IndSpec_nP SS) (shiftE (k + LENGTH tele) 0 (consList ys (consList vs (consList ps rho)))) = ps` by
       metis_tac[read3_readEnv_append] >>
     `REVERSE (MAP (interp L M' phi' (consList ys (consList vs (consList ps rho)))) es) =
       IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList ys (consList vs (envP L ps))) es` by
       metis_tac[read3_idxVals_append] >>
     res_tac >>
     drule_all IndSpec_Reader_famAt_fit >> simp[] >> disch_then (K ALL_TAC) >>
     irule EQ_SYM >> irule IndSpec_reflBody_eq_self >> simp[] >>
     metis_tac[IndSpec_Reader_admAt]) >>
  Cases_on `SS.nest` >> fs[IndSpec_fieldScoped_def, IndSpec_fieldDom_def, IndSpec_IdxFitAt_def, IndSpec_fieldSet_def] >>
  metis_tac[IndSpec_Reader_classTy_fit]
QED

(* Lean: Fragment.IndSpec.NestFit  Read.lean:650 *)
Definition IndSpec_NestFit_def:
  IndSpec_NestFit L SS M phi <=> !N. SS.nest = SOME N ==> !ps. FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi
    SS.toIndBase.lparams) N ps)
End

(* Lean: Fragment.IndSpec.NestFit_of_plain  Read.lean:660 *)
Theorem IndSpec_NestFit_of_plain:
  IndLib L ==> SS.nest = NONE ==> IndSpec_NestFit L SS M phi
Proof
  simp[IndSpec_NestFit_def] >> rw[]
QED

(* Lean: Fragment.IndSpec.NestFit_of  Read.lean:664 *)
Theorem IndSpec_NestFit_of:
  IndLib L ==> SS.nest = SOME N ==> (!ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) ==> IndSpec_NestFit L SS M
    phi
Proof
  simp[IndSpec_NestFit_def] >> rw[]
QED

(* Lean: Fragment.IndSpec.Reader.fieldDom_wd  Read.lean:671 *)
Theorem IndSpec_Reader_fieldDom_wd:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> IndSpec_fieldScoped SS env k
    f ==> LENGTH vs = k ==> LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  WellDenoted L M' phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS k f) ==> SetLib_IsTy L (interp L M'
    phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS k f)) ==> IndSpec_NestFit L SS M phi ==>
  IndSpec_IdxFitAt L SS M phi ps vs f /\ interp L M' phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS k f)
    = IndSpec_fieldSet L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps vs f
Proof
  rpt (gen_tac ORELSE disch_tac) >> imp_res_tac read3_setlib >>
  `IndSpec_IdxFitAt L SS M phi ps vs f` suffices_by metis_tac[IndSpec_Reader_fieldDom_fit] >>
  Cases_on `f` >- simp[IndSpec_IdxFitAt_def] >-
    (rename1 `IndSpec_fieldScoped SS env k (Field_reflexive tele es)` >>
     fs[IndSpec_fieldDom_def, IndSpec_fieldScoped_def, IndSpec_IdxFitAt_def] >> rpt strip_tac >>
     `CtxAgree L M' M phi' (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
        (consList vs (consList ps rho)) (consList vs (envP L ps)) tele` by
       (irule IndSpec_Reader_agree_tele >> simp[AC ADD_ASSOC ADD_COMM] >>
        qexistsl_tac [`FF`,`env`] >> fs[AC ADD_ASSOC ADD_COMM]) >>
     `FitsVals L M' phi' (consList vs (consList ps rho)) tele ys` by metis_tac[FitsVals_congr2] >>
     `LENGTH ys = LENGTH tele` by metis_tac[FitsVals_length] >>
     `WellDenoted L M' phi' (consList ys (consList vs (consList ps rho))) (IndSpec_famAt SS (k + LENGTH tele) es) /\
      interp L M' phi' (consList ys (consList vs (consList ps rho))) (IndSpec_famAt SS (k + LENGTH tele) es) <> L.pt` by
       (Cases_on `tele = []` >-
          (`ys = []` by fs[] >> fs[Expr_mkPis_def, consList_def] >>
           metis_tac[SetLib_IsTy_ne_pt]) >>
        fs[WellDenoted_mkPis] >> metis_tac[SetLib_IsTy_ne_pt]) >>
     `readEnv (IndSpec_nP SS) (shiftE (k + LENGTH tele) 0 (consList ys (consList vs (consList ps rho)))) = ps` by
       metis_tac[read3_readEnv_append] >>
     `REVERSE (MAP (interp L M' phi' (consList ys (consList vs (consList ps rho)))) es) =
       IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList ys (consList vs (envP L ps))) es` by
       metis_tac[read3_idxVals_append] >>
     drule_all IndSpec_Reader_famAt_wd >> simp[]) >>
  Cases_on `SS.nest` >> fs[IndSpec_fieldScoped_def, IndSpec_IdxFitAt_def, IndSpec_NestFit_def]
QED

(* Lean: Fragment.IndSpec.CtxWD_append'  Read.lean:719 *)
Theorem IndSpec_CtxWD_append':
  IndLib L ==> CtxWD L M' phi' rho (Gamma ++ Delta) ==>
  CtxWD L M' phi' rho Delta /\ (!ws. FitsVals L M' phi' rho Delta ws ==> CtxWD L M' phi' (consList ws rho) Gamma)
Proof
  strip_tac >> imp_res_tac read3_setlib >>
  Induct_on `Gamma` >- simp[CtxWD_def] >>
  simp[CtxWD_cons] >> rpt strip_tac >> res_tac >>
  imp_res_tac FitsVals_length >>
  `FitsVals L M' phi' rho (Gamma ++ Delta) (vs ++ ws)` by
    metis_tac[FitsVals_append] >>
  qpat_x_assum `!zs. FitsVals L M' phi' rho (Gamma ++ Delta) zs ==> _`
    (qspec_then `vs ++ ws` mp_tac) >> simp[consList_append]
QED
