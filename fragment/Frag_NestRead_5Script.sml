Theory Frag_NestRead_5
Libs intLib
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
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4

(* Lean: Fragment.IndSpec.ClassFits_iff_FitsFields  NestRead.lean:957 *)
Theorem IndSpec_ClassFits_iff_FitsFields:
  !SS N (L : 'V lib) M. IndLib L ==> SS.nest = SOME N ==>
  !ls ps. IndSpec_adm L SS ls (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) =
    IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps) ==>
  !fields fs. (IndSpec_ClassFits L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
    (\x. T) ps (IndSpec_classFields SS N fields) fs <=>
  IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classFields SS N fields) fs)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct >> Cases_on `fs` >>
  simp[IndSpec_classFields_def, IndSpec_ClassFits_def, IndSpec_FitsFields_def] >>
  rpt gen_tac >>
  `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps
     (IndSpec_classFields SS N fields) t ==> LENGTH t = LENGTH fields` by
    metis_tac[IndSpec_FitsFields_length, IndSpec_length_classFields] >>
  eq_tac >> strip_tac >> simp[] >>
  metis_tac[IndSpec_classFieldSet_classField]
QED

(* Lean: Fragment.IndSpec.Reader.read_ihTy'  NestRead.lean:988 *)
Theorem IndSpec_Reader_read_ihTy':
  !SS (L : 'V lib) M phi env M' phi' FF. IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  !c. (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) ==>
  !kf. MEM kf (CtorSpec_recFields c) ==>
  !l oo ihsE fs os ps rho. LENGTH ihsE = l ==> LENGTH fs = LENGTH c.fields ==>
  LENGTH os = oo ==> 0 < oo ==> (SND kf = Field_container ==> 2 <= oo) ==>
  LENGTH ps = IndSpec_nP SS ==>
  interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (IndSpec_ihTy (LENGTH c.fields) (FST kf) l oo (SND kf)) =
  IndSpec_ihSetN L SS M phi ps (List_getD os (oo - 1) L.pt) (List_getD os (oo - 2) L.pt) fs kf
Proof
  rpt strip_tac >> PairCases_on `kf` >>
  qpat_x_assum `MEM _ (CtorSpec_recFields _)` (mp_tac o MATCH_MP (SPEC_ALL mem_recFields)) >>
  simp[] >> strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `kf0 <= LENGTH c.fields` by intLib.ARITH_TAC >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - kf0) = kf0` by intLib.ARITH_TAC >>
  `IndSpec_fieldScoped SS env kf0 kf1` by
    (qpat_x_assum `!i f. oEL i c.fields = SOME f ==> _`
       (qspecl_then [`LENGTH c.fields - 1 - kf0`,`kf1`] mp_tac) >> simp[]) >>
  `DROP (LENGTH c.fields - kf0) fs = IndSpec_earlier fs kf0` by
    simp[IndSpec_earlier_def] >>
  `consList ihsE (consList fs (consList os (consList ps rho)))
      (LENGTH c.fields - 1 - kf0 + l) = IndSpec_fieldVal L fs kf0` by
    (qpat_x_assum `LENGTH ihsE = l` (fn th =>
       PURE_REWRITE_TAC[GSYM th, consList_ge, IndSpec_fieldVal_def]) >> simp[] >>
     irule IndSpec_consList_getD >> simp[] >> intLib.ARITH_TAC) >>
  `!j. j <= oo /\ 0 < j ==>
    consList ihsE (consList fs (consList os (consList ps rho)))
      (LENGTH c.fields + l + oo - j) = List_getD os (oo - j) L.pt` by
    (rpt strip_tac >>
     `LENGTH c.fields + l + oo - j = (oo - j + LENGTH fs) + LENGTH ihsE` by intLib.ARITH_TAC >>
     pop_assum (fn th => PURE_REWRITE_TAC[th, consList_ge]) >>
     irule IndSpec_consList_getD >> simp[] >> intLib.ARITH_TAC) >>
  Cases_on `kf1` >> fs[Field_isRec_def, IndSpec_fieldScoped_def] >| [
    rename1 `Field_reflexive tele es` >>
    simp[IndSpec_ihTy_def, IndSpec_ihSetN_def, interp_mkPis] >>
    `!GG. piCtx L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
       (Expr_liftCtx (\t TT. Expr_atCtx (LENGTH c.fields) kf0 l oo t TT) tele) GG =
       piCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
         (consList (DROP (LENGTH c.fields - kf0) fs) (envP L ps)) tele
         (\r. GG (consList (readEnv (LENGTH tele) r)
           (consList ihsE (consList fs (consList os (consList ps rho))))))` by
      (gen_tac >> irule IndSpec_Reader_piCtx_liftCtx_atCtx >> simp[] >>
       qexistsl_tac [`FF`,`env`] >> simp[]) >>
    simp[] >>
    irule piCtx_congr >> simp[] >> rpt strip_tac >>
    rename1 `FitsVals _ _ _ _ tele ys` >>
    `LENGTH ys = LENGTH tele` by metis_tac[FitsVals_length] >>
    `1 <= oo` by intLib.ARITH_TAC >>
    qpat_x_assum `LENGTH ys = LENGTH tele` (fn th =>
      PURE_REWRITE_TAC[GSYM th] >>
      simp[readEnv_consList, consList_ge, interp_mkAppN_appList,
        interp_bvar, MAP_APPEND, MAP_MAP_o, combinTheory.o_DEF, interp_varsAt, shiftE_def,
        IndSpec_idxVals_def] >> assume_tac th) >>
    `l + (oo + (LENGTH ys + LENGTH c.fields)) - 1 =
       (LENGTH c.fields + l + oo - 1) + LENGTH ys` by intLib.ARITH_TAC >>
    `l + (LENGTH ys + LENGTH c.fields) - (kf0 + 1) =
       (LENGTH c.fields - 1 - kf0 + l) + LENGTH ys` by intLib.ARITH_TAC >>
    ntac 2 (pop_assum (fn th => PURE_REWRITE_TAC[th, consList_ge])) >>
    simp[interp_atCtx] >>
    `l + LENGTH c.fields - (kf0 + 1) = LENGTH c.fields - (kf0 + 1) + l` by intLib.ARITH_TAC >>
    pop_assum (fn th => PURE_REWRITE_TAC[th]) >>
    CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[readEnv_consList] >>
    AP_TERM_TAC >> simp[] >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
    ONCE_REWRITE_TAC[GSYM consList_append] >> irule IndSpec_Reader_read >>
    simp[] >> qexistsl_tac [`FF`,`env`,`IndSpec_nP SS + kf0 + LENGTH tele`] >>
    qpat_x_assum `DROP _ fs = IndSpec_earlier fs kf0` (K ALL_TAC) >>
    simp[IndSpec_earlier_def] >> intLib.ARITH_TAC,
    simp[IndSpec_ihTy_def, IndSpec_ihSetN_def, interp_mkAppN_appList, interp_bvar] >>
    `l + LENGTH c.fields - (kf0 + 1) = LENGTH c.fields - (kf0 + 1) + l` by intLib.ARITH_TAC >>
    pop_assum (fn th => PURE_REWRITE_TAC[th]) >> simp[]
  ]
QED

(* Lean: Fragment.IndSpec.Reader.fits_ihCtxAux'  NestRead.lean:1047 *)
Theorem IndSpec_Reader_fits_ihCtxAux':
  !SS (L : 'V lib) M phi env M' phi' FF. IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  !c. (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) ==>
  !oo fs os ps rho. LENGTH fs = LENGTH c.fields ==> LENGTH os = oo ==> 0 < oo ==>
  ((?i. oEL i c.fields = SOME Field_container) ==> 2 <= oo) ==> LENGTH ps = IndSpec_nP SS ==>
  !ex. ex.m = List_getD os (oo - 1) L.pt ==> ex.m1 = List_getD os (oo - 2) L.pt ==>
  !ks. (!kf. MEM kf ks ==> MEM kf (CtorSpec_recFields c)) ==>
  !ihs l ihsE. LENGTH ihsE = l ==>
  (FitsVals L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (IndSpec_ihCtxAux (LENGTH c.fields) oo ks l) (REVERSE ihs) <=>
  ListRel (IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps ex fs) ks ihs)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `LENGTH ihsE = l` mp_tac >>
  map_every qid_spec_tac [`ihsE`,`l`,`ihs`] >>
  qpat_x_assum `!kf. MEM kf ks ==> _` mp_tac >>
  qid_spec_tac `ks` >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  Induct >> simp[IndSpec_ihCtxAux_def] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `ihs` >> fs[ListRel_def, FitsVals_def] >-
    (rpt strip_tac >> imp_res_tac FitsVals_length >> fs[]) >-
    (rpt strip_tac >> imp_res_tac FitsVals_length >> fs[IndSpec_length_ihCtxAux]) >>
  `MEM h (CtorSpec_recFields c)` by metis_tac[] >>
  `Field_isRec (SND h) /\ (SND h = Field_container ==> 2 <= oo)` by
    (drule mem_recFields >> strip_tac >> simp[] >> metis_tac[]) >>
  `IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps ex fs h h' <=>
    L.Mem h' (interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
      (IndSpec_ihTy (LENGTH c.fields) (FST h) (LENGTH ihsE) oo (SND h)))` by
    (qspecl_then [`SS`,`L`,`M`,`phi`,`ps`,`ex`,`fs`,`h`] mp_tac IndSpec_IhTypedN_iff >>
     qspecl_then [`SS`,`L`,`M`,`phi`,`env`,`M'`,`phi'`,`FF`] mp_tac IndSpec_Reader_read_ihTy' >>
     impl_tac >- simp[] >> impl_tac >- simp[] >>
     disch_then (qspec_then `c` mp_tac) >> impl_tac >- simp[] >>
     disch_then (qspec_then `h` mp_tac) >> impl_tac >- simp[] >>
     disch_then (qspecl_then [`LENGTH ihsE`,`oo`,`ihsE`,`fs`,`os`,`ps`,`rho`] mp_tac) >> simp[]) >>
  `FitsVals L M' phi' (consList [h'] (consList ihsE (consList fs (consList os (consList ps rho)))))
     (IndSpec_ihCtxAux (LENGTH c.fields) oo ks (LENGTH ihsE + 1)) (REVERSE t) <=>
   ListRel (IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps ex fs) ks t` by
    (qpat_x_assum `!ihs ihsE. FitsVals _ _ _ _ _ _ <=> _`
       (qspecl_then [`t`,`h'::ihsE`] mp_tac) >> simp[consList_def, ADD1]) >>
  eq_tac >> strip_tac >-
    (imp_res_tac FitsVals_length >>
     `LENGTH (REVERSE t) = LENGTH (IndSpec_ihCtxAux (LENGTH c.fields) oo ks (LENGTH ihsE + 1))` by
       fs[IndSpec_length_ihCtxAux] >>
     qpat_x_assum `FitsVals _ _ _ _ (_ ++ _) _` mp_tac >>
     simp[FitsVals_append, FitsVals_def, consList_nil]) >>
  `LENGTH (REVERSE t) = LENGTH (IndSpec_ihCtxAux (LENGTH c.fields) oo ks (LENGTH ihsE + 1))` by
    (imp_res_tac IndSpec_ListRel_length' >> simp[IndSpec_length_ihCtxAux]) >>
  simp[FitsVals_append, FitsVals_def, consList_nil] >> fs[]
QED
