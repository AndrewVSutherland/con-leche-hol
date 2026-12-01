Theory Frag_NestIota_15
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
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14

Theorem take_drop_boundary:
  !pre suf k. LENGTH pre = k ==>
  TAKE k (pre ++ suf) = pre /\ DROP k (pre ++ suf) = suf
Proof
  rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> simp[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED

Theorem reversed_zip_agreement:
  !xs ys z. LENGTH xs = LENGTH ys ==>
  (!p. MEM p (ZIP (REVERSE xs,REVERSE ys)) ==>
       FST p <> z ==> SND p <> z ==> FST p = SND p) ==>
  !p. MEM p (ZIP (xs,ys)) ==> FST p <> z ==> SND p <> z ==> FST p = SND p
Proof
  metis_tac[List_mem_zip_reverse]
QED

Theorem block_context_wdN:
  SetLib L ==> LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
  !v. CtxWD L M v (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `EnvModel L env M` by fs[BlockModel_def] >>
  `?TT. Infer lo env [] (IndSpec_indType SS) TT` by (fs[IndSpec_OkN_def] >> metis_tac[]) >>
  `InferSem L env M v [] (IndSpec_indType SS) TT` by (irule infer_sound >> simp[] >> qexists_tac `lo` >> simp[]) >>
  qpat_x_assum `InferSem L env M v [] _ _` mp_tac >>
  simp[InferSem_def] >> disch_then (qspec_then `base L` mp_tac) >>
  simp[Sat_nil,IndSpec_indType_def,WellDenoted_mkPis]
QED

(* Lean: Fragment.IndSpec.rec_rule_lawN  NestIota.lean:2373 *)
Theorem IndSpec_rec_rule_lawN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !j c. (oEL j SS.toIndBase.ctors = SOME c) ==>
  RecRuleLaw L (IndSpec_M3N L SS M N) SS.toIndBase.recName (IndSpec_recInfoN SS N) (IndSpec_nP SS)
    ((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) (((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK
    N)) + IndSpec_nI SS) <| ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhsN SS N c j; inst
    := NONE; k := F |> (IndSpec_ctorInfo SS c)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `IndLib L` by fs[] >> `LevelOracle lo` by fs[] >>
  `UnivLib L` by fs[IndLib_def] >> `SetLib L` by fs[UnivLib_def] >>
  `IndSpec_Scoped SS env` by (fs[IndSpec_OkN_def] >> metis_tac[]) >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL,EL_MEM] >>
  simp[RecRuleLaw_def, IndSpec_recInfoN_def, IndSpec_ctorInfo_def, TeleFitV_instL] >>
  rpt gen_tac >> rpt disch_tac >>
  qabbrev_tac `MR = IndSpec_M3N L SS M N` >>
  qabbrev_tac `vr = Level_substVal phi (IndSpec_recLparams SS) us` >>
  qabbrev_tac `vc = Level_substVal phi SS.toIndBase.lparams usj` >>
  qabbrev_tac `ls = MAP vr SS.toIndBase.lparams` >>
  `MAP vc SS.toIndBase.lparams = ls` by
    (unabbrev_all_tac >> metis_tac[IndSpec_block_valuation_eq]) >>
  `IndSpec_Reader L SS env M vr (IndSpec_Fam L SS M) MR vr` by
    (qunabbrev_tac `MR` >>
     drule_all IndSpec_reader3N >> disch_then (qspec_then `vr` mp_tac) >>
     simp[IndSpec_Reader2_def]) >>
  qabbrev_tac `major = appList L (MR c.name (MAP (Level_eval phi) usj)) ys` >>
  `LENGTH (xs ++ [major]) = LENGTH (IndSpec_recCtxN SS N)` by
    (simp[IndSpec_length_recCtxN,IndSpec_oN_def] >> decide_tac) >>
  `FitsVals L MR vr rho (IndSpec_recCtxN SS N) (major :: REVERSE xs)` by
    (qpat_x_assum `TeleFitV L MR vr rho _ _` mp_tac >>
     simp[IndSpec_recTypeN_eq,TeleFitV_mkPis,REVERSE_APPEND]) >>
  drule_all IndSpec_fits_recCtxN_split >>
  disch_then (qx_choosel_then [`tt`,`iss`,`minsK`,`mins`,`m1`,`mm`,`ps`] strip_assume_tac) >>
  `tt = major` by fs[] >>
  qpat_x_assum `tt = major` SUBST_ALL_TAC >>
  `REVERSE xs = iss ++ minsK ++ mins ++ [m1;mm] ++ ps` by fs[] >>
  `xs = REVERSE ps ++ [mm;m1] ++ REVERSE mins ++ REVERSE minsK ++ REVERSE iss` by
    (pop_assum (mp_tac o AP_TERM ``REVERSE : 'V list -> 'V list``) >>
     PURE_REWRITE_TAC [REVERSE_REVERSE,REVERSE_APPEND,APPEND_ASSOC,REVERSE_DEF,APPEND] >> simp[]) >>
  qabbrev_tac `ps2 = REVERSE (TAKE (IndSpec_nP SS) ys)` >>
  qabbrev_tac `fs0 = REVERSE (DROP (IndSpec_nP SS) ys)` >>
  `LENGTH ps2 = IndSpec_nP SS` by
    (qunabbrev_tac `ps2` >> simp[LENGTH_TAKE_EQ]) >>
  `LENGTH fs0 = LENGTH c.fields` by (qunabbrev_tac `fs0` >> simp[LENGTH_DROP]) >>
  `ys = REVERSE ps2 ++ REVERSE fs0` by
    simp[Abbr`ps2`,Abbr`fs0`,TAKE_DROP] >>
  `FitsVals L MR vr rho (IndSpec_recCtxN SS N)
      (major :: (iss ++ minsK ++ mins ++ [m1;mm] ++ ps))` by
    (qpat_x_assum `FitsVals L MR vr rho _ (major :: REVERSE xs)` mp_tac >>
     simp[APPEND_ASSOC]) >>
  qspecl_then [`SS`,`N`,`L`,`M`,`vr`,`env`,`MR`,`vr`] mp_tac
    IndSpec_Reader_fits_recCtxN_iff >>
  simp[] >> disch_then (qspecl_then [`rho`,`major`,`iss`,`minsK`,`mins`,`m1`,`mm`,`ps`] mp_tac) >>
  simp[] >> strip_tac >>
  `CtxWD L M (IndSpec_psi SS ls) (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)` by
    (irule block_context_wdN >> metis_tac[]) >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  `TAKE (IndSpec_nP SS) ys = REVERSE ps2` by
    (qpat_x_assum `ys = _` SUBST1_TAC >> simp[take_drop_boundary]) >>
  `TAKE (IndSpec_nP SS) xs = REVERSE ps` by
    (qpat_x_assum `xs = _` SUBST1_TAC >>
     qspecl_then [`REVERSE ps`,`[mm;m1] ++ REVERSE mins ++ REVERSE minsK ++ REVERSE iss`,`IndSpec_nP SS`]
       mp_tac take_drop_boundary >> simp[APPEND_ASSOC]) >>
  `TeleFitV L MR vc rho (IndSpec_ctorType SS c) (REVERSE ps2 ++ REVERSE fs0)` by metis_tac[] >>
  `!pp ff. LENGTH pp = IndSpec_nP SS ==> LENGTH ff = LENGTH c.fields ==>
     TeleFitV L MR vc rho (IndSpec_ctorType SS c) (REVERSE pp ++ REVERSE ff) ==>
     FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params pp /\
     IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls pp) pp c.fields ff /\
     appList L (MR c.name (MAP (Level_eval phi) usj)) (REVERSE pp ++ REVERSE ff) =
       IndSpec_ctorVal L SS ls j ff` by
    (qunabbrev_tac `MR` >> qunabbrev_tac `vc` >>
     qpat_x_assum `IndLib L /\ LevelOracle lo`
       (fn h => qspecl_then [`env`,`SS`,`N`] mp_tac (MATCH_MP IndSpec_ctor_appN h)) >>
     simp[] >> disch_then (qspec_then `M` mp_tac) >>
     simp[] >> disch_then (qspecl_then [`phi`,`rho`,`usj`] mp_tac) >>
     simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!pp ff. _` (qspecl_then [`ps2`,`fs0`] mp_tac) >> simp[] >> strip_tac >>
  `CtxTy L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params` by (irule CtxWD_ty >> simp[]) >>
  `ps2 = ps` by
    (irule FitsVals_eq_of_cond >>
     qexistsl_tac [`SS.toIndBase.params`,`L`,`M`,`IndSpec_psi SS ls`,`base L`] >>
     simp[] >> qspecl_then [`ps2`,`ps`,`L.pt`] mp_tac reversed_zip_agreement >> simp[]) >>
  qpat_x_assum `ps2 = ps` SUBST_ALL_TAC >>
  qabbrev_tac `pre = ((REVERSE ps ++ [mm;m1]) ++ REVERSE mins) ++ REVERSE minsK` >>
  `xs = pre ++ REVERSE iss` by simp[Abbr`pre`,APPEND_ASSOC] >>
  `LENGTH pre = IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
    (simp[Abbr`pre`] >> decide_tac) >>
  `DROP (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)) xs = REVERSE iss` by
    (qpat_x_assum `xs = pre ++ _` SUBST1_TAC >> simp[take_drop_boundary, AC ADD_COMM ADD_ASSOC]) >>
  qabbrev_tac `rs = MAP (Expr_instL SS.toIndBase.lparams usj) (Expr_varsAt (LENGTH c.fields) (IndSpec_nP SS))` >>
  qabbrev_tac `ri = MAP (Expr_instL SS.toIndBase.lparams usj) c.idx` >>
  qabbrev_tac `ui = MAP (Level_subst SS.toIndBase.lparams usj) (IndSpec_lvls SS)` >>
  `piBodyV rho (Expr_instL SS.toIndBase.lparams usj (IndSpec_ctorType SS c)) ys =
   SOME (Expr_mkAppN (Expr_const SS.toIndBase.name ui) (rs ++ ri), consList (fs0 ++ ps) rho)` by
    (qpat_x_assum `ys = REVERSE ps ++ REVERSE fs0` SUBST1_TAC >>
     `LENGTH (REVERSE ps ++ REVERSE fs0) = LENGTH (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
        (simp[IndSpec_length_fieldCtx] >> fs[IndSpec_nP_def] >> decide_tac) >>
     simp[piBodyV_instL,IndSpec_ctorType_def,piBodyV_mkPis,REVERSE_APPEND,
       IndSpec_famAt_def,Expr_instL_mkAppN,Expr_instL_def,Abbr`rs`,Abbr`ri`,Abbr`ui`,SF ETA_ss]) >>
  `LENGTH rs = IndSpec_nP SS` by simp[Abbr`rs`,Expr_varsAt_def,LENGTH_COUNT_LIST] >>
  qpat_x_assum `!rho' II lsI rps ridx. piBodyV _ _ _ = _ ==> _`
    (qspecl_then [`consList (fs0 ++ ps) rho`,`SS.toIndBase.name`,`ui`,`rs`,`ri`] mp_tac) >>
  simp[AC ADD_COMM ADD_ASSOC] >> strip_tac >>
  `LENGTH c.idx = IndSpec_nI SS /\
   (!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e)` by
    (qpat_x_assum `IndSpec_Scoped SS env` mp_tac >> simp[IndSpec_Scoped_def] >> metis_tac[]) >>
  qabbrev_tac `iv = IndSpec_idxVals L SS M ls (consList fs0 (envP L ps)) c.idx` >>
  `IndSpec_Reader L SS env M vc (IndSpec_Fam L SS M) MR vc` by
    (qunabbrev_tac `MR` >>
     drule_all IndSpec_reader3N >> disch_then (qspec_then `vc` mp_tac) >>
     simp[IndSpec_Reader2_def]) >>
  `REVERSE (MAP (interp L MR vc (consList fs0 (consList ps rho))) c.idx) = iv` by
    (qunabbrev_tac `iv` >> qpat_x_assum `MAP vc SS.toIndBase.lparams = ls` (SUBST1_TAC o SYM) >>
     irule IndSpec_Reader_idxVals_eq >> conj_tac >- simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`,`env`,`IndSpec_nP SS + LENGTH c.fields`] >>
     simp[] >> decide_tac) >>
  `MAP (interp L MR phi (consList (fs0 ++ ps) rho)) ri = REVERSE iv` by
    (qpat_x_assum `REVERSE (MAP (interp L MR vc _) _) = iv`
       (mp_tac o AP_TERM ``REVERSE : 'V list -> 'V list``) >>
     PURE_REWRITE_TAC [REVERSE_REVERSE] >>
     simp[Abbr`ri`,MAP_MAP_o,combinTheory.o_DEF,interp_instL,consList_append,Abbr`vc`,SF ETA_ss]) >>
  `WellDenoted L MR vr rho (IndSpec_ctorType SS c)` by
    (qunabbrev_tac `MR` >> irule IndSpec_wd_ctorTypeN >> metis_tac[]) >>
  `SetLib_IsTy L (interp L MR vr rho (IndSpec_ctorType SS c))` by
    (qunabbrev_tac `MR` >> irule IndSpec_ty_ctorTypeN >> metis_tac[]) >>
  `IndSpec_NestFit L SS M vr` by (irule IndSpec_nestFit >> metis_tac[]) >>
  `FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices iv` by
    (qunabbrev_tac `ls` >>
     qunabbrev_tac `iv` >>
     drule_all IndSpec_Reader_idxFit_of_wd >> simp[]) >>
  `CtxTy L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices` by
    (irule CtxWD_ty >> simp[envP_def]) >>
  `!p. MEM p (ZIP (REVERSE iv,REVERSE iss)) ==>
       FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by
    (qpat_x_assum `!p. MEM p (ZIP (MAP (interp L MR phi _) ri,_)) ==> _` mp_tac >>
     simp[take_drop_boundary,AC ADD_COMM ADD_ASSOC]) >>
  `LENGTH iv = LENGTH iss` by simp[Abbr`iv`,IndSpec_idxVals_def] >>
  `iv = iss` by
    (irule FitsVals_eq_of_cond >>
     qexistsl_tac [`SS.toIndBase.indices`,`L`,`M`,`IndSpec_psi SS ls`,`envP L ps`] >>
     simp[] >> qspecl_then [`iv`,`iss`,`L.pt`] mp_tac reversed_zip_agreement >> simp[]) >>
  qpat_x_assum `iv = iss` (SUBST_ALL_TAC o SYM) >>
  `major = IndSpec_ctorVal L SS ls j fs0` by
    (qunabbrev_tac `major` >> metis_tac[]) >>
  qpat_x_assum `MAP (Level_eval phi) usj = _` (assume_tac o SYM) >>
  `appList L (MR c.name (MAP (Level_eval phi) usj)) ys = IndSpec_ctorVal L SS ls j fs0` by
    fs[Abbr`major`] >>
  qpat_x_assum `xs = pre ++ _` SUBST_ALL_TAC >>
  qpat_x_assum `ys = REVERSE ps ++ REVERSE fs0` SUBST_ALL_TAC >>
  qunabbrev_tac `pre` >> qunabbrev_tac `iv` >> qunabbrev_tac `ls` >>
  qunabbrev_tac `MR` >> qunabbrev_tac `vr` >>
  qpat_x_assum `IndLib L /\ LevelOracle lo`
    (fn h => qspecl_then [`env`,`SS`,`N`] mp_tac (MATCH_MP IndSpec_rec_rule_coreN h)) >>
  simp[] >> disch_then (qspec_then `M` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`phi`,`rho`,`us`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`ps`,`mins`,`minsK`,`fs0`,`mm`,`m1`] mp_tac) >>
  simp[AC ADD_COMM ADD_ASSOC]
QED
