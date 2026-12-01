Theory Frag_Read_5
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4

(* Lean: Fragment.IndSpec.ihSet  Read.lean:1005 *)
Definition IndSpec_ihSet_def:
  (IndSpec_ihSet L SS M phi ps m fs (k, Field_reflexive tele es) =
    piCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList (IndSpec_earlier fs k) (envP L ps)) tele
      (\rho'.
      appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) rho' es) ++
        [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))]))) /\
  (IndSpec_ihSet L SS M phi ps m fs (k, Field_ordinary AA) = L.pt) /\
  (IndSpec_ihSet L SS M phi ps m fs (k, Field_container) = UnivLib_empty L)
End

(* Lean: Fragment.IndSpec.IhTyped_iff  Read.lean:1016 *)
Theorem IndSpec_IhTyped_iff:
  IndLib L ==> Field_isRec (SND kf) ==> (IndSpec_IhTyped L SS M (MAP phi SS.toIndBase.lparams) ps m fs kf ih <=>
    L.Mem ih (IndSpec_ihSet L SS M phi ps m fs kf))
Proof
  PairCases_on `kf` >> Cases_on `kf1` >>
  simp[Field_isRec_def, IndSpec_IhTyped_def, IndSpec_ihSet_def] >>
  metis_tac[IndLib_def, UnivLib_not_mem_empty]
QED

(* Lean: Fragment.IndSpec.Reader.piCtx_liftCtx_atCtx  Read.lean:1025 *)
Theorem IndSpec_Reader_piCtx_liftCtx_atCtx:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH ihsE = l ==> LENGTH fs = nF ==> LENGTH os = oo
    ==> k <= nF ==> LENGTH ps = IndSpec_nP SS ==>
  (!t TT. oEL t tele = SOME TT ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t))
    TT) ==>
  piCtx L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (Expr_liftCtx (\t TT. Expr_atCtx nF
    k l oo t TT) tele) GG =
  piCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList (DROP (nF - k) fs) (envP L ps)) tele
    (\rho'. GG (consList (readEnv (LENGTH tele) rho') (consList ihsE (consList fs (consList os (consList ps
      rho))))))
Proof
  rpt gen_tac >> rpt (disch_tac ORELSE gen_tac) >>
  `SetLib L` by metis_tac[IndLib_def, UnivLib_def] >>
  qpat_x_assum `!t TT. _` mp_tac >>
  qid_spec_tac `GG` >> qid_spec_tac `tele` >>
  Induct >- simp[Expr_liftCtx_def, piCtx_nil, readEnv_def, COUNT_LIST_def, consList_def] >>
  rpt gen_tac >> disch_tac >>
  `!t TT. oEL t tele = SOME TT ==>
    Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT` by
    (rpt strip_tac >> qpat_x_assum `!t TT. oEL t (_::_) = SOME TT ==> _`
       (qspecl_then [`SUC t`,`TT`] mp_tac) >> simp[oEL_def, ADD1]) >>
  simp[Expr_liftCtx_cons, piCtx_cons] >>
  irule piCtx_congr >> simp[] >> rpt strip_tac >>
  `LENGTH vs = LENGTH tele` by metis_tac[FitsVals_length] >>
  simp[readEnv_consList, interp_atCtx] >>
  `interp L M' phi' (consList vs (consList (DROP (nF - k) fs) (consList ps rho))) h =
   interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
     (consList vs (consList (DROP (nF - k) fs) (envP L ps))) h` by
    (ONCE_REWRITE_TAC[GSYM consList_append] >> irule IndSpec_Reader_read >> simp[] >>
     qexistsl_tac [`FF`,`env`,`IndSpec_nP SS + k + LENGTH tele`] >>
     simp[LENGTH_DROP] >>
     qpat_x_assum `!t TT. oEL t (_::_) = SOME TT ==> _` (qspecl_then [`0`,`h`] mp_tac) >> simp[oEL_def]) >>
  simp[] >> irule SetLib_piV_congr >> simp[] >> rpt strip_tac >>
  `LENGTH (x::vs) = SUC (LENGTH tele)` by simp[] >>
  pop_assum (fn th =>
    let val rd = MATCH_MP readEnv_consList th |> Q.SPEC `consList (DROP (nF - k) fs) (envP L ps)`
    in PURE_REWRITE_TAC[REWRITE_RULE[consList_def] rd, consList_def] end) >> REFL_TAC
QED

(* Lean: Fragment.IndSpec.Reader.read_ihTy  Read.lean:1068 *)
Theorem IndSpec_Reader_read_ihTy:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> SS.nest = NONE ==> MEM c
    SS.toIndBase.ctors ==> MEM kf (CtorSpec_recFields c) ==>
  LENGTH ihsE = l ==> LENGTH fs = (LENGTH c.fields) ==> LENGTH os = oo ==> 0 < oo ==> LENGTH ps = IndSpec_nP SS ==>
  interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (IndSpec_ihTy (LENGTH c.fields)
    (FST kf) l oo (SND kf)) = IndSpec_ihSet L SS M phi ps (List_getD os (oo - 1) L.pt) fs kf
Proof
  rpt gen_tac >> rpt disch_tac >> PairCases_on `kf` >>
  drule mem_recFields >> simp[] >> strip_tac >>
  `SetLib L` by metis_tac[IndLib_def, UnivLib_def] >>
  `IndSpec_fieldScoped SS env kf0 kf1` by
    (fs[IndSpec_Scoped_def] >>
     qpat_x_assum `!cc. MEM cc _ ==> _` (qspec_then `c` mp_tac) >> simp[] >>
     strip_tac >>
     qpat_x_assum `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped _ _ _ _`
       (qspecl_then [`LENGTH c.fields - (kf0 + 1)`,`kf1`] mp_tac) >>
     `LENGTH c.fields - (LENGTH c.fields - (kf0 + 1) + 1) = kf0` by decide_tac >> simp[]) >>
  Cases_on `kf1` >> gs[Field_isRec_def, IndSpec_fieldScoped_def] >>
  rename1 `Field_reflexive tele es` >>
  `kf0 <= LENGTH c.fields` by decide_tac >>
  simp[IndSpec_ihTy_def, IndSpec_ihSet_def, interp_mkPis] >>
  `!GG. piCtx L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
    (Expr_liftCtx (\t TT. Expr_atCtx (LENGTH c.fields) kf0 l oo t TT) tele) GG =
   piCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
     (consList (IndSpec_earlier fs kf0) (envP L ps)) tele
     (\rho'. GG (consList (readEnv (LENGTH tele) rho')
       (consList ihsE (consList fs (consList os (consList ps rho))))))` by
    (gen_tac >> simp[IndSpec_earlier_def] >> irule IndSpec_Reader_piCtx_liftCtx_atCtx >>
     simp[] >> qexistsl_tac [`FF`,`env`] >> simp[]) >>
  pop_assum (simp o single) >> irule piCtx_congr >> simp[] >> rpt strip_tac >>
  `LENGTH vs = LENGTH tele` by metis_tac[FitsVals_length] >>
  simp[readEnv_consList, interp_mkAppN_appList, interp_bvar, MAP_MAP_o, o_DEF,
       interp_varsAt, shiftE_zero_zero, IndSpec_idxVals_def] >>
  `consList vs (consList ihsE (consList fs (consList os (consList ps rho))))
       (l + (oo + (LENGTH tele + LENGTH c.fields)) - 1) = List_getD os (oo - 1) L.pt` by
    (`l + (oo + (LENGTH tele + LENGTH c.fields)) - 1 =
        ((oo - 1 + LENGTH fs) + LENGTH ihsE) + LENGTH vs` by decide_tac >>
     pop_assum SUBST1_TAC >> PURE_REWRITE_TAC[consList_ge] >>
     irule IndSpec_consList_getD >> simp[] >> decide_tac) >>
  `consList vs (consList ihsE (consList fs (consList os (consList ps rho))))
       (l + (LENGTH tele + LENGTH c.fields) - (kf0 + 1)) =
       List_getD fs (LENGTH c.fields - (kf0 + 1)) L.pt` by
    (`l + (LENGTH tele + LENGTH c.fields) - (kf0 + 1) =
        (LENGTH c.fields - (kf0 + 1) + LENGTH ihsE) + LENGTH vs` by decide_tac >>
     pop_assum SUBST1_TAC >> PURE_REWRITE_TAC[consList_ge] >>
     irule IndSpec_consList_getD >> simp[] >> decide_tac) >>
  simp[IndSpec_fieldVal_def] >> AP_TERM_TAC >> simp[] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[interp_atCtx] >>
  simp[IndSpec_earlier_def] >> ONCE_REWRITE_TAC[GSYM consList_append] >> irule IndSpec_Reader_read >> simp[] >>
  qexistsl_tac [`FF`,`env`,`IndSpec_nP SS + kf0 + LENGTH tele`] >>
  simp[LENGTH_DROP]
QED

(* Lean: Fragment.IndSpec.ListRel.length'  Read.lean:1119 *)
Theorem IndSpec_ListRel_length':
  ListRel RR l1 l2 ==> LENGTH l1 = LENGTH l2
Proof
  qid_spec_tac `l2` >> Induct_on `l1` >> Cases_on `l2` >>
  simp[ListRel_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.length_ihCtxAux  Read.lean:1126 *)
Theorem IndSpec_length_ihCtxAux:
  LENGTH (IndSpec_ihCtxAux nF oo ll l) = LENGTH ll
Proof
  qid_spec_tac `l` >> Induct_on `ll` >> simp[IndSpec_ihCtxAux_def]
QED

(* Lean: Fragment.IndSpec.getD_append_length  Read.lean:1131 *)
Theorem IndSpec_getD_append_length:
  IndLib L ==> List_getD (vs ++ [v]) (LENGTH vs) L.pt = v
Proof
  simp[List_getD_def, oEL_THM, EL_APPEND_EQN, Option_getD_def]
QED

(* Lean: Fragment.IndSpec.Reader.fits_ihCtxAux  Read.lean:1135 *)
Theorem IndSpec_Reader_fits_ihCtxAux:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> SS.nest = NONE ==> MEM c
    SS.toIndBase.ctors ==>
  LENGTH fs = (LENGTH c.fields) ==> LENGTH os = oo ==> 0 < oo ==> LENGTH ps = IndSpec_nP SS ==>
  (!kf. MEM kf ll ==> MEM kf (CtorSpec_recFields c)) ==> LENGTH ihsE = l ==>
  (FitsVals L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))) (IndSpec_ihCtxAux (LENGTH
    c.fields) oo ll l) (REVERSE ihs) <=> ListRel (IndSpec_IhTyped L SS M (MAP phi SS.toIndBase.lparams) ps
    (List_getD os (oo - 1) L.pt) fs) ll ihs)
Proof
  rpt gen_tac >> rpt (disch_tac ORELSE gen_tac) >>
  `SetLib L` by metis_tac[IndLib_def, UnivLib_def] >>
  qpat_x_assum `LENGTH ihsE = l` mp_tac >>
  qpat_x_assum `!kf. MEM kf ll ==> _` mp_tac >>
  qid_spec_tac `ihsE` >> qid_spec_tac `l` >> qid_spec_tac `ihs` >> qid_spec_tac `ll` >>
  Induct >-
    (gen_tac >> Cases_on `ihs` >>
     simp[IndSpec_ihCtxAux_def, ListRel_def, FitsVals_def, REVERSE_DEF] >>
     rpt strip_tac >> drule_then drule FitsVals_length >> simp[]) >>
  gen_tac >> Cases_on `ihs` >-
    (simp[IndSpec_ihCtxAux_def, ListRel_def, FitsVals_def, APPEND_EQ_CONS] >>
     rpt strip_tac >> drule_then drule FitsVals_length >> simp[IndSpec_length_ihCtxAux]) >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  fs[MEM] >>
  simp[IndSpec_ihCtxAux_def, ListRel_def, REVERSE_DEF] >>
  `Field_isRec (SND h)` by metis_tac[mem_recFields] >>
  `interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
      (IndSpec_ihTy (LENGTH c.fields) (FST h) l oo (SND h)) =
    IndSpec_ihSet L SS M phi ps (List_getD os (oo - 1) L.pt) fs h` by
    metis_tac[IndSpec_Reader_read_ihTy] >>
  qpat_x_assum `!ihs ihsE'. FitsVals _ _ _ _ _ _ <=> _`
    (qspecl_then [`t`,`h'::ihsE`] assume_tac) >>
  qpat_x_assum `LENGTH ihsE = l` (SUBST_ALL_TAC o SYM) >>
  fs[consList_def, ADD1] >>
  Cases_on `LENGTH t = LENGTH ll` >-
    (simp[FitsVals_append, IndSpec_length_ihCtxAux, FitsVals_def, consList_def, IndSpec_IhTyped_iff, ADD1]) >>
  eq_tac >> strip_tac >-
    (drule_then drule FitsVals_length >> simp[IndSpec_length_ihCtxAux]) >>
  metis_tac[IndSpec_ListRel_length']
QED

(* Lean: Fragment.IndSpec.Reader₂.read_concl_args  Read.lean:1179 *)
Theorem IndSpec_Reader2_read_concl_args:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==> Env_findQ env SS.toIndBase.name
    = NONE ==> oEL j SS.toIndBase.ctors = SOME c ==> LENGTH ihsE = nIh ==> LENGTH fs = (LENGTH c.fields) ==> LENGTH
    os = oo ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps)
    ps c.fields fs ==> (!k f. oEL ((LENGTH c.fields) - 1 - k) c.fields = SOME f ==> k < (LENGTH c.fields) ==>
    IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f) ==>
  MAP (interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))) (MAP (Expr_atCtx (LENGTH
    c.fields) (LENGTH c.fields) nIh oo 0) c.idx ++ [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS)) (Expr_varsAt
    (nIh + (LENGTH c.fields) + oo) (IndSpec_nP SS) ++ Expr_varsAt nIh (LENGTH c.fields))]) = REVERSE
    (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++ [IndSpec_ctorVal L
    SS (MAP phi SS.toIndBase.lparams) j fs]
Proof
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by metis_tac[IndLib_def, UnivLib_def] >>
  `MEM c SS.toIndBase.ctors` by (fs[oEL_EQ_EL] >> metis_tac[EL_MEM]) >>
  `(!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - (i + 1)) f) /\
   (!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e)` by
    (fs[IndSpec_Scoped_def] >> metis_tac[]) >>
  qpat_x_assum `IndSpec_Reader2 L env SS M phi M' phi'` (strip_assume_tac o REWRITE_RULE[IndSpec_Reader2_def]) >>
  `MAP (Level_eval phi') (IndSpec_lvls SS) = MAP phi SS.toIndBase.lparams` by
    metis_tac[IndSpec_Reader_lvls_map] >>
  simp[MAP_APPEND, MAP_MAP_o, o_DEF, IndSpec_idxVals_def] >>
  sg `MAP (\e. interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
                 (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) nIh oo 0 e)) c.idx =
      MAP (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList fs (envP L ps))) c.idx` >-
    (irule MAP_CONG >> simp[] >> rpt strip_tac >>
     sg `interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
            (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) nIh oo 0 x) =
         interp L M' phi' (consList fs (consList ps rho)) x` >-
       (qpat_x_assum `SetLib L` (fn sl => mp_tac (Q.SPECL
          [`M'`,`phi'`,`LENGTH c.fields`,`LENGTH c.fields`,`nIh`,`oo`,`0`,`[]`,`ihsE`,`fs`,`os`,`ps`,`rho`,`x`]
          (MATCH_MP interp_atCtx sl))) >> simp[consList_def]) >>
     simp[] >> irule IndSpec_Reader_read >> simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`,`env`,`IndSpec_nP SS + LENGTH c.fields`] >> simp[]) >>
  simp[interp_mkAppN_appList, interp_const, MAP_APPEND, interp_varsAt] >>
  sg `shiftE (nIh + (oo + LENGTH c.fields)) 0 (consList ihsE (consList fs (consList os (consList ps rho)))) =
    consList ps rho` >-
    (PURE_REWRITE_TAC[FUN_EQ_THM, shiftE_def] >> REWRITE_TAC[DECIDE ``!i:num. ~(i < 0)``] >>
     gen_tac >> BETA_TAC >> rename1 `consList ihsE _ (i + _) = _` >>
     `i + (nIh + (oo + LENGTH c.fields)) = ((i + LENGTH os) + LENGTH fs) + LENGTH ihsE` by decide_tac >>
     pop_assum SUBST1_TAC >> REWRITE_TAC[consList_ge]) >>
  `!ls. M' c.name ls = IndSpec_ctorSet L SS M ls j c` by metis_tac[] >>
  simp[shiftE_consList', readEnv_consList, GSYM REVERSE_APPEND] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M1 L SS M)
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))` by
    (irule IndSpec_reader1A >> simp[] >> rpt strip_tac >>
     irule IndSpec_Reader_admAt >> simp[] >> metis_tac[]) >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    metis_tac[IndSpec_Reader_fits_params] >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList ps (base L))
     (IndSpec_fieldCtx SS c.fields) fs` by
    (irule IndSpec_Reader_fits_fieldCtx_of_idx >> simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`,`M`,`env`,`phi`] >> simp[]) >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
     (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) (fs ++ ps)` by
    simp[FitsVals_append, IndSpec_length_fieldCtx] >>
  simp[IndSpec_ctorSet_def, appList_lamCtx, consList_append, readEnv_consList]
QED
