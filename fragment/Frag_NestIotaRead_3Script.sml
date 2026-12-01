Theory Frag_NestIotaRead_3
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
  Frag_IotaRead_1 Frag_IotaRead_2 Frag_IotaRead_3 Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2 Frag_InstallNest_3 Frag_InstallNest_4
  Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7 Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2
  Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5 Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8
  Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11 Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14
  Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17 Frag_NestIota_18 Frag_NestIota_19 Frag_NestIotaRead_1
  Frag_NestIotaRead_2

(* Lean: Fragment.IndSpec.rule_holdsN  NestIotaRead.lean:238 *)
Theorem IndSpec_rule_holdsN:
  !(L : 'V lib) lo env SS N. IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
    !M. BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
    !vals. LENGTH vals = LENGTH (IndSpec_recLparams SS) ==>
    !i rl. oEL i (IndSpec_rulesN SS N) = SOME rl ==>
      RuleHolds L (IndSpec_M3N L SS M N) (valOf (IndSpec_recLparams SS) vals)
        (IndSpec_M3N L SS M N SS.toIndBase.recName vals) (IndSpec_recTypeN SS N)
        (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)) i rl
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  disch_tac >> disch_tac >> rpt (gen_tac ORELSE disch_tac) >>
  `IndLib L` by fs[] >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `i < IndSpec_n SS` by fs[IndSpec_rulesN_def,oEL_EQ_EL,LENGTH_COUNT_LIST] >>
  qabbrev_tac `c = EL i SS.toIndBase.ctors` >>
  `oEL i SS.toIndBase.ctors = SOME c` by simp[oEL_EQ_EL,GSYM IndSpec_n_def,Abbr`c`] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL,MEM_EL] >>
  `List_getD SS.toIndBase.ctors i <|name := ""; fields := []; idx := []|> = c`
    by simp[List_getD_def,Option_getD_def] >>
  `rl = (<|ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhsN SS N c i;
           inst := NONE; k := F|> : RecRule)` by
    (qpat_x_assum `oEL i (IndSpec_rulesN SS N) = SOME rl` mp_tac >>
     simp[IndSpec_rulesN_def,oEL_EQ_EL,EL_MAP,EL_COUNT_LIST,LENGTH_COUNT_LIST]) >>
  pop_assum SUBST_ALL_TAC >>
  rewrite_tac[RuleHolds_def,IndSpec_motivePos_recTypeN,IndSpec_minorsOf_recTypeN] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `mot = IndSpec_nP SS` by fs[] >> pop_assum SUBST_ALL_TAC >>
  `q = IndSpec_nP SS + 2 + i` by
    (qpat_x_assum `oEL i (minorsOf _ _ _) = SOME q` mp_tac >>
     simp[IndSpec_minorsOf_recTypeN,oEL_EQ_EL,EL_MAP,EL_COUNT_LIST,LENGTH_COUNT_LIST]) >>
  pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `LENGTH xs = _` (strip_assume_tac o MATCH_MP IndSpec_split_prefixN) >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  qabbrev_tac `phi = valOf (IndSpec_recLparams SS) vals` >>
  `IndSpec_Reader2 L env SS M phi (IndSpec_M3N L SS M N) phi`
    by metis_tac[IndSpec_reader3N] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi`
    by fs[IndSpec_Reader2_def] >>
  `IndSpec_recCtxN SS N =
     (IndSpec_famVars SS (IndSpec_oN SS N) :: IndSpec_indicesAt SS (IndSpec_oN SS N)) ++
     (IndSpec_extrasN SS N ++ SS.toIndBase.params)` by simp[IndSpec_recCtxN_def] >>
  `LENGTH (REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK) =
   LENGTH (IndSpec_extrasN SS N ++ SS.toIndBase.params)`
     by simp[IndSpec_length_extras_params] >>
  `REVERSE (REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK) =
     ((minsK ++ mins) ++ [m1; m']) ++ ps` by simp[REVERSE_APPEND,APPEND_ASSOC] >>
  `LENGTH ((minsK ++ mins) ++ [m1; m']) = LENGTH (IndSpec_extrasN SS N)`
    by (simp[IndSpec_length_extrasN,IndSpec_oN_def] >> decide_tac) >>
  qpat_x_assum `TeleFitV _ _ _ _ (IndSpec_recTypeN SS N) _` mp_tac >>
  rewrite_tac[IndSpec_recTypeN_def] >>
  qpat_x_assum `IndSpec_recCtxN SS N = _` (fn th => rewrite_tac[th]) >>
  ONCE_REWRITE_TAC[Expr_mkPis_append] >>
  simp[TeleFitV_mkPis,FitsVals_append] >>
  strip_tac >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps`
    by (mp_tac (Q.INST [`FF` |-> `IndSpec_Fam L SS M`, `env` |-> `env`,
                  `rho` |-> `base L`, `ps` |-> `ps`, `M'` |-> `IndSpec_M3N L SS M N`,
                  `phi'` |-> `phi`] (Q.INST_TYPE [`:'a` |-> `:'V`] IndSpec_Reader_fits_params)) >> simp[]) >>
  drule IndSpec_fits_extrasN_iff' >>
  disch_then (qspecl_then [`env`,`SS`,`N`,`M`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`phi`,`base L`,`ps`,`minsK`,`mins`,`m1`,`m'`] mp_tac) >>
  simp[] >> strip_tac >>
  qabbrev_tac `minsE = REVERSE (TAKE i (REVERSE mins))` >>
  `i <= LENGTH (REVERSE mins)` by simp[] >>
  `LENGTH minsE = i` by simp[Abbr`minsE`,LENGTH_TAKE] >>
  `TAKE (IndSpec_nP SS + 2 + i) (REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK) =
    REVERSE (minsE ++ [m1; m'] ++ ps)` by
    (`IndSpec_nP SS + 2 + i <= LENGTH (REVERSE ps ++ [m'; m1] ++ REVERSE mins)` by simp[] >>
     qpat_x_assum `_ <= LENGTH (REVERSE ps ++ [m'; m1] ++ REVERSE mins)`
       (fn th => rewrite_tac[MATCH_MP TAKE_APPEND1 th]) >>
     `LENGTH (REVERSE ps ++ [m'; m1]) <= IndSpec_nP SS + 2 + i` by simp[] >>
     qpat_x_assum `LENGTH (REVERSE ps ++ [m'; m1]) <= _`
       (fn th => rewrite_tac[MATCH_MP TAKE_APPEND2 th]) >>
     simp[Abbr`minsE`,REVERSE_APPEND,APPEND_ASSOC]) >>
  `IndSpec_nP SS + 2 + i < LENGTH (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))`
    by (simp[IndSpec_length_extras_params] >> decide_tac) >>
  `!xs. oEL (IndSpec_nP SS + 2 + i) (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params) ++ xs) =
         oEL (IndSpec_nP SS + 2 + i) (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))` by
    (gen_tac >> qpat_x_assum `_ < LENGTH (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))` (fn th =>
       rewrite_tac[oEL_THM, MATCH_MP EL_APPEND1 th, th]) >>
     simp[IndSpec_length_extras_params] >> decide_tac) >>
  `oEL (IndSpec_nP SS + 2 + i) (REVERSE (IndSpec_recCtxN SS N)) = SOME (IndSpec_minorTyN SS c i)` by
    (rewrite_tac[IndSpec_recCtxN_reverse] >>
     qpat_x_assum `!xs. oEL _ (_ ++ xs) = _` (fn th => rewrite_tac[th]) >>
     mp_tac (Q.INST [`j` |-> `i`,`SS` |-> `SS`,`N` |-> `N`] IndSpec_extras_at_minorN) >>
     simp[]) >>
  `LENGTH (REVERSE (minsE ++ [m1; m'] ++ ps)) = IndSpec_nP SS + 2 + i`
    by (simp[] >> decide_tac) >>
  drule Expr_piBodyV_mkPis_at >>
  disch_then (qspecl_then
      [`Expr_mkAppN (Expr_bvar (IndSpec_nI SS + IndSpec_oN SS N))
           (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0])`,
       `REVERSE (minsE ++ [m1; m'] ++ ps)`] mp_tac) >>
  simp[] >> disch_then (qspec_then `base L` strip_assume_tac) >>
  qpat_x_assum `piBodyV _ (IndSpec_recTypeN SS N) _ = _` mp_tac >>
  simp[IndSpec_recTypeN_def,Once consList_append] >> strip_tac >>
  qpat_x_assum `IndSpec_minorTyN SS c i = D` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `consList _ _ = rhoq` (SUBST_ALL_TAC o SYM) >>
  `LENGTH (minsE ++ [m1; m']) = 2 + i` by (simp[] >> decide_tac) >>
  qabbrev_tac `fs = REVERSE ys` >>
  `LENGTH ys = LENGTH c.fields` by fs[] >>
  `LENGTH fs = LENGTH c.fields` by simp[Abbr`fs`] >>
  qpat_x_assum `TeleFitV _ _ _ _ (IndSpec_minorTyN SS c i) _` mp_tac >>
  rewrite_tac[IndSpec_minorTyN_shape] >>
  drule TeleFitV_mkPis_append >>
  disch_then (mp_tac o REWRITE_RULE[APPEND_NIL] o Q.SPECL
    [`IndSpec_M3N L SS M N`,`phi`,`IndSpec_fieldCtxAt SS c (2 + i)`,`ys`,`[]`]) >>
  simp[IndSpec_length_fieldCtxAt] >>
  disch_then (fn th => simp[th]) >>
  strip_tac >>
  `FitsVals L (IndSpec_M3N L SS M N) phi (consList ps (base L)) (IndSpec_fieldCtx SS c.fields) fs` by
    (qpat_x_assum `FitsVals _ _ _ _ (IndSpec_fieldCtxAt _ _ _) _` mp_tac >>
     simp[IndSpec_fieldCtxAt_def,FitsVals_liftCtx_liftN]) >>
  `CtxWD L (IndSpec_M3N L SS M N) phi (consList ps (base L)) (IndSpec_fieldCtx SS c.fields)` by
    (irule IndSpec_wdFieldCtxN >> metis_tac[]) >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_nestFit] >>
  `!j f. oEL j c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - j) f`
    by fs[IndSpec_Scoped_def] >>
  mp_tac (Q.INST [`fields` |-> `c.fields`,`vs` |-> `fs`, `FF` |-> `IndSpec_Fam L SS M`,
                  `rho` |-> `base L`, `M'` |-> `IndSpec_M3N L SS M N`,`phi'` |-> `phi`]
                 (Q.INST_TYPE [`:'a` |-> `:'V`] IndSpec_Reader_fits_fieldCtx)) >>
  simp[] >> strip_tac >>
  qpat_x_assum `OPTION_MAP _ (piBodyV _ (IndSpec_minorTyN SS c i) _) = _` mp_tac >>
  simp[IndSpec_minorTyN_shape,piBodyV_mkPis,IndSpec_length_fieldCtxAt,conclV_mkPis,conclV_mkAppN_bvar] >>
  strip_tac >>
  simp[Expr_args_mkAppN,Expr_args_bvar] >>
  mp_tac (Q.INST [`ihsE` |-> `REPLICATE (LENGTH (IndSpec_ihCtxAt c (2 + i))) L.pt`,
                 `nIh` |-> `LENGTH (CtorSpec_recFields c)`, `oo` |-> `2 + i`,
                 `fs` |-> `fs`, `ps` |-> `ps`, `j` |-> `i`, `os` |-> `minsE ++ [m1; m']`,
                 `rho` |-> `base L`, `M'` |-> `IndSpec_M3N L SS M N`, `phi'` |-> `phi`]
                 (Q.INST_TYPE [`:'a` |-> `:'V`] IndSpec_Reader2_read_concl_args)) >>
  simp[IndSpec_length_ihCtxAt] >> strip_tac >>
  fs[] >>
  `Level_substVal phi (IndSpec_recLparams SS) (MAP Level_ofNat vals) = phi`
    by simp[Abbr`phi`,Level_substVal_ofNat] >>
  qspecl_then [`L`,`lo`] mp_tac (GENL [``L:'V lib``,``lo:oracle``] IndSpec_rec_rule_coreN) >>
  simp[] >> disch_then (qspecl_then [`env`,`SS`,`N`] mp_tac) >>
  simp[] >> disch_then (qspec_then `M` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`phi`,`base L`,`MAP Level_ofNat vals`] mp_tac) >>
  simp[Level_map_eval_ofNat,interp_instL] >>
  disch_then (qspecl_then [`i`,`c`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`ps`,`mins`,`minsK`,`fs`,`m'`,`m1`] mp_tac) >>
  `LENGTH (REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK) =
    IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by simp[] >>
  `!zs. TAKE (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N))
    (REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK ++ zs) =
    REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK` by
    (gen_tac >> qpat_x_assum `LENGTH (REVERSE ps ++ _ ++ _ ++ _) = _`
       (fn th => rewrite_tac[GSYM th,TAKE_LENGTH_APPEND])) >>
  `!zs. DROP (IndSpec_nP SS) (REVERSE ps ++ zs) = zs` by
    (gen_tac >> `LENGTH (REVERSE ps) = IndSpec_nP SS` by simp[] >>
     pop_assum (fn th => rewrite_tac[GSYM th,DROP_LENGTH_APPEND])) >>
  asm_rewrite_tac[] >>
  fs[APPEND_ASSOC,IndSpec_nP_def,Abbr`fs`]
QED
