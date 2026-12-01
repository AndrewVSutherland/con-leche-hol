Theory Frag_Read_7
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6

Theorem recCtx_SetLib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.IndSpec.Reader.fits_recCtx_iff  Read.lean:1450 *)
Theorem IndSpec_Reader_fits_recCtx_iff:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH isv = IndSpec_nI SS
    ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==>
  (FitsVals L M' phi' rho (IndSpec_recCtx SS) (t :: (isv ++ mins ++ [m] ++ ps)) <=>
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ L.Mem m (interp
     L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) /\
   FitsVals L M' phi' (cons m (consList ps rho)) (IndSpec_minorsCtx SS) mins /\ FitsVals L M (IndSpec_psi SS (MAP
     phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv /\ L.Mem t (FF (MAP phi SS.toIndBase.lparams)
     ps isv))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[recCtx_SetLib] >>
  drule_all IndSpec_Reader_fits_params >> strip_tac >>
  drule_all IndSpec_Reader_fits_indices >> strip_tac >>
  `LENGTH (mins ++ [m]) = IndSpec_n SS + 1` by simp[] >>
  `!r. consList mins (cons m r) = consList (mins ++ [m]) r` by
    simp[consList_append, consList_def] >>
  `FitsVals L M' phi' (consList (mins ++ [m]) (consList ps rho))
     (IndSpec_indicesAt SS (IndSpec_n SS + 1)) isv <=>
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
     (envP L ps) SS.toIndBase.indices isv` by
    simp[IndSpec_indicesAt_def, FitsVals_liftCtx_liftN] >>
  `consList (mins ++ (m :: ps)) rho = consList (mins ++ [m]) (consList ps rho)` by
    REWRITE_TAC[consList_append, consList_def] >>
  `consList (isv ++ (mins ++ (m :: ps))) rho =
   consList isv (consList (mins ++ [m]) (consList ps rho))` by
    REWRITE_TAC[consList_append, consList_def] >>
  PURE_REWRITE_TAC[IndSpec_recCtx_def, GSYM APPEND_ASSOC, APPEND] >>
  simp[FitsVals_cons, FitsVals_append, IndSpec_length_indicesAt,
       IndSpec_length_minorsCtx, consList_def] >>
  eq_tac >> strip_tac >>
  `interp L M' phi' (consList isv (consList (mins ++ [m]) (consList ps rho)))
     (IndSpec_famVars SS (IndSpec_n SS + 1)) = FF (MAP phi SS.toIndBase.lparams) ps isv` by
    (irule IndSpec_Reader_read_famVars >> metis_tac[]) >>
  simp[] >> fs[]
QED

(* Lean: Fragment.IndSpec.fits_recCtx_split  Read.lean:1481 *)
Theorem IndSpec_fits_recCtx_split:
  IndLib L ==> FitsVals L M' phi' rho (IndSpec_recCtx SS) vs ==>
  ?t isv mins m ps. vs = t :: (isv ++ mins ++ [m] ++ ps) /\ LENGTH isv = IndSpec_nI SS /\ LENGTH mins = IndSpec_n
    SS /\ LENGTH ps = IndSpec_nP SS
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[recCtx_SetLib] >>
  drule_all FitsVals_length >> simp[IndSpec_length_recCtx] >> disch_tac >>
  Cases_on `vs` >> fs[] >>
  rename1 `LENGTH rest` >>
  Cases_on `DROP (IndSpec_n SS) (DROP (IndSpec_nI SS) rest)` >>
  qpat_assum `DROP _ _ = _` (assume_tac o Q.AP_TERM `LENGTH`) >>
  fs[LENGTH_DROP] >> TRY numLib.DECIDE_TAC >>
  rename1 `DROP _ _ = motive :: ps` >>
  qexistsl_tac [`TAKE (IndSpec_nI SS) rest`,
                `TAKE (IndSpec_n SS) (DROP (IndSpec_nI SS) rest)`, `motive`, `ps`] >>
  conj_tac
  >- (PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND, CONS_11] >>
      qpat_x_assum `DROP _ _ = _` (SUBST1_TAC o SYM) >>
      PURE_REWRITE_TAC[TAKE_DROP] >> REFL_TAC) >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP] >> numLib.DECIDE_TAC
QED
