Theory Frag_NestIotaRead_4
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
  Frag_NestIotaRead_2 Frag_NestIotaRead_3

(* Lean: Fragment.IndSpec.rule_holds1  NestIotaRead.lean:328 *)
Theorem IndSpec_rule_holds1:
  !(L : 'V lib) lo env SS N. IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
    !M. BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
    !vals. LENGTH vals = LENGTH (IndSpec_recLparams SS) ==>
    !i rl. oEL i (IndSpec_rules1 SS N) = SOME rl ==>
      RuleHolds L (IndSpec_M3N L SS M N) (valOf (IndSpec_recLparams SS) vals)
        (IndSpec_M3N L SS M N N.aux vals) (IndSpec_rec1Type SS N)
        (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)) i rl
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> gen_tac >> disch_tac >> disch_tac >>
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  (* Identify the constructor and its minor slot. *)
  `i < NestInfo_nK N` by fs[IndSpec_rules1_def, oEL_EQ_EL, LENGTH_COUNT_LIST] >>
  `?c. oEL i N.K.ctors = SOME c` by simp[oEL_THM, GSYM NestInfo_nK_def] >>
  `List_getD N.K.ctors i <| name := ""; fields := []; idx := [] |> = c` by
    simp[List_getD_def, Option_getD_def] >>
  `rl = <| ctor := c.name; nfields := LENGTH c.fields;
      rhs := IndSpec_rule1Rhs SS N c i; inst := SOME (N.lsK, IndSpec_classArgs SS N 0); k := F |>` by
    fs[IndSpec_rules1_def, oEL_EQ_EL, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST] >>
  qpat_x_assum `oEL i (IndSpec_rules1 SS N) = SOME rl` kall_tac >>
  qpat_x_assum `rl = _` SUBST_ALL_TAC >>
  PURE_REWRITE_TAC[RuleHolds_def] >> rpt strip_tac >>
  `mot = IndSpec_nP SS + 1` by fs[IndSpec_motivePos_rec1Type] >>
  qpat_x_assum `mot = _` SUBST_ALL_TAC >>
  `q = IndSpec_nP SS + 2 + IndSpec_n SS + i` by
    (qpat_x_assum `oEL i (minorsOf _ _ _) = SOME q`
       (mp_tac o REWRITE_RULE [IndSpec_minorsOf_rec1Type]) >>
     simp[oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]) >>
  qpat_x_assum `oEL i (minorsOf _ _ _) = SOME q` kall_tac >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  (* Read the parameters, motives, and minors from the prefix. *)
  drule IndSpec_split_prefixN >> disch_then strip_assume_tac >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  qabbrev_tac `phi = valOf (IndSpec_recLparams SS) vals` >>
  qabbrev_tac `MM = IndSpec_M3N L SS M N` >>
  qabbrev_tac `xs = REVERSE ps ++ [m';m1] ++ REVERSE mins ++ REVERSE minsK` >>
  `REVERSE xs = (minsK ++ mins ++ [m1;m']) ++ ps` by simp[Abbr`xs`, REVERSE_APPEND, APPEND_ASSOC] >>
  `LENGTH xs = LENGTH (IndSpec_extrasN SS N ++ SS.toIndBase.params)` by
    simp[IndSpec_length_extras_params, Abbr`xs`] >>
  `?body. IndSpec_rec1Type SS N = Expr_mkPis (IndSpec_extrasN SS N ++ SS.toIndBase.params) body` by
    (qexists_tac `Expr_pi (IndSpec_classTy SS N (IndSpec_oN SS N))
       (Expr_mkAppN (Expr_bvar (IndSpec_oN SS N - 1)) [Expr_bvar 0])` >>
     simp[IndSpec_rec1Type_eq, IndSpec_rec1Ctx_def, Expr_mkPis_def]) >>
  `FitsVals L MM phi (base L) (IndSpec_extrasN SS N ++ SS.toIndBase.params) ((minsK ++ mins ++ [m1;m']) ++ ps)` by
    metis_tac[TeleFitV_mkPis] >>
  `LENGTH (minsK ++ mins ++ [m1;m']) = LENGTH (IndSpec_extrasN SS N)` by
    (simp[IndSpec_length_extrasN, IndSpec_oN_def] >> decide_tac) >>
  `FitsVals L MM phi (base L) SS.toIndBase.params ps /\
   FitsVals L MM phi (consList ps (base L)) (IndSpec_extrasN SS N) (minsK ++ mins ++ [m1;m'])` by
    metis_tac[FitsVals_append] >>
  `L.Mem m' (interp L MM phi (consList ps (base L)) (IndSpec_motiveTy SS)) /\
   L.Mem m1 (interp L MM phi (cons m' (consList ps (base L))) (IndSpec_motiveTy1 SS N)) /\
   FitsVals L MM phi (consList [m1;m'] (consList ps (base L))) (IndSpec_minorsCtxN SS) mins /\
   FitsVals L MM phi (consList (mins ++ [m1;m']) (consList ps (base L))) (IndSpec_minorsCtxK SS N) minsK` by
    metis_tac[IndSpec_fits_extrasN_iff', Abbr`MM`, APPEND_ASSOC] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) MM phi` by
    metis_tac[IndSpec_reader3N, IndSpec_Reader2_def, Abbr`MM`] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    metis_tac[IndSpec_Reader_fits_params] >>
  (* Locate the minor domain and its interpretation environment. *)
  qabbrev_tac `ms = REVERSE (TAKE i (REVERSE minsK))` >>
  `LENGTH ms = i` by (simp[Abbr`ms`] >> irule LENGTH_TAKE >> simp[] >> decide_tac) >>
  qabbrev_tac `os = ms ++ mins ++ [m1;m']` >>
  `LENGTH os = 2 + IndSpec_n SS + i` by (simp[Abbr`os`] >> decide_tac) >>
  `TAKE (IndSpec_nP SS + 2 + IndSpec_n SS + i) xs = REVERSE (os ++ ps)` by
    (qabbrev_tac `pre = REVERSE ps ++ [m';m1] ++ REVERSE mins` >>
     `xs = pre ++ REVERSE minsK` by simp[Abbr`xs`, Abbr`pre`, APPEND_ASSOC] >>
     `REVERSE (os ++ ps) = pre ++ TAKE i (REVERSE minsK)` by
       simp[Abbr`os`, Abbr`ms`, Abbr`pre`, REVERSE_APPEND, APPEND_ASSOC] >>
     `IndSpec_nP SS + 2 + IndSpec_n SS + i = LENGTH pre + i` by
       (simp[Abbr`pre`] >> decide_tac) >>
     asm_rewrite_tac[] >>
     once_rewrite_tac[rich_listTheory.TAKE_APPEND] >>
     simp[listTheory.TAKE_LENGTH_TOO_LONG, ADD_SUB2]) >>
  `oEL (IndSpec_nP SS + 2 + IndSpec_n SS + i) (REVERSE (IndSpec_rec1Ctx SS N)) =
    SOME (IndSpec_minorTyK SS N c i)` by
    (once_rewrite_tac[IndSpec_rec1Ctx_reverse] >>
     qabbrev_tac `ctx = REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params)` >>
     qabbrev_tac `k = IndSpec_nP SS + 2 + IndSpec_n SS + i` >>
     `k < LENGTH ctx` by (simp[Abbr`ctx`, Abbr`k`, IndSpec_length_extras_params] >> decide_tac) >>
     `!more. oEL k (ctx ++ more) = oEL k ctx` by
       (gen_tac >> `k < LENGTH (ctx ++ more)` by (simp[] >> decide_tac) >>
        asm_rewrite_tac[oEL_THM, EL_APPEND_EQN]) >>
     `oEL k ctx = SOME (IndSpec_minorTyK SS N c i)` by
       metis_tac[Abbr`ctx`, Abbr`k`, IndSpec_extras_at_minorK] >>
     asm_rewrite_tac[]) >>
  `LENGTH (REVERSE (os ++ ps)) = IndSpec_nP SS + 2 + IndSpec_n SS + i` by
    (simp[] >> decide_tac) >>
  `?BB. piBodyV (base L) (IndSpec_rec1Type SS N) (REVERSE (os ++ ps)) =
          SOME (Expr_pi (IndSpec_minorTyK SS N c i) BB, consList (os ++ ps) (base L))` by
    (once_rewrite_tac[IndSpec_rec1Type_eq] >> metis_tac[Expr_piBodyV_mkPis_at, REVERSE_REVERSE]) >>
  `D = IndSpec_minorTyK SS N c i /\ rhoq = consList os (consList ps (base L))` by
    metis_tac[Expr_11, SOME_11, PAIR_EQ, consList_append] >>
  qpat_x_assum `D = _` SUBST_ALL_TAC >>
  qpat_x_assum `rhoq = _` SUBST_ALL_TAC >>
  (* Transport field fitting to the source model. *)
  `LENGTH ys = LENGTH (IndSpec_classCtor SS N c).fields` by
    simp[IndSpec_classCtor_def, IndSpec_length_classFields] >>
  qabbrev_tac `CCc = IndSpec_classCtor SS N c` >>
  qabbrev_tac `oo = 2 + IndSpec_n SS + i` >>
  qabbrev_tac `fs0 = REVERSE ys` >>
  `LENGTH fs0 = LENGTH CCc.fields` by simp[Abbr`fs0`] >>
  `LENGTH ys = LENGTH (IndSpec_fieldCtxAt SS CCc oo)` by simp[IndSpec_length_fieldCtxAt] >>
  `?b. IndSpec_minorTyK SS N c i = Expr_mkPis (IndSpec_fieldCtxAt SS CCc oo) b` by
    (qunabbrev_tac `CCc` >> qunabbrev_tac `oo` >> once_rewrite_tac[IndSpec_minorTyK_shape] >> metis_tac[]) >>
  `FitsVals L MM phi (consList os (consList ps (base L))) (IndSpec_fieldCtxAt SS CCc oo) fs0` by
    (`REVERSE ys = fs0 /\ ys ++ [] = ys` by simp[Abbr`fs0`] >>
     metis_tac[TeleFitV_mkPis_append]) >>
  `FitsVals L MM phi (consList ps (base L)) (IndSpec_fieldCtx SS CCc.fields) fs0` by
    metis_tac[FitsVals_liftCtx_liftN, IndSpec_fieldCtxAt_def, Abbr`oo`] >>
  `CtxWD L MM phi (base L) (IndSpec_rec1Ctx SS N)` by
    ( `WellDenoted L MM phi (base L) (IndSpec_rec1Type SS N)` by metis_tac[IndSpec_wd_rec1Type, Abbr`MM`] >>
      metis_tac[IndSpec_rec1Type_eq, WellDenoted_mkPis]) >>
  `CtxWD L MM phi (consList ps (base L)) (IndSpec_extrasN SS N)` by
    metis_tac[IndSpec_wd_extrasN_of_rec1Ctx] >>
  `CtxWD L MM phi (consList ps (base L)) (IndSpec_fieldCtx SS CCc.fields)` by
    metis_tac[IndSpec_wdFieldCtxK, Abbr`MM`, Abbr`CCc`] >>
  `IndSpec_Scoped (NestInfo_KS N) env /\
   (!j d. oEL j N.K.ctors = SOME d ==> !ls. M d.name ls = IndSpec_ctorSet L (NestInfo_KS N) M ls j d)` by
    metis_tac[IndSpec_K_law] >>
  `MEM c N.K.ctors` by fs[oEL_EQ_EL, EL_MEM] >>
  `!j f. oEL j CCc.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH CCc.fields - 1 - j) f` by
    metis_tac[IndSpec_classCtor_fieldScoped, Abbr`CCc`] >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_nestFit] >>
  `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
     (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps CCc.fields fs0` by
    metis_tac[IndSpec_Reader_fits_fieldCtx] >>
  (* Read the conclusion at the container constructor value. *)
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  qabbrev_tac `ni = LENGTH (CtorSpec_recFields CCc)` >>
  qabbrev_tac `ihs = REPLICATE (LENGTH (IndSpec_ihCtxAt CCc oo)) L.pt` >>
  `LENGTH ihs = ni` by simp[Abbr`ihs`, Abbr`ni`, IndSpec_length_ihCtxAt] >>
  `FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices
     (IndSpec_memberIdx L SS M ls N ps)` by metis_tac[IndSpec_memberIdx_fits, Abbr`ls`] >>
  `IndSpec_NestFacts L SS M ls N` by metis_tac[IndSpec_nestFacts, Abbr`ls`] >>
  `IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_z SS ls` by
    metis_tac[IndSpec_NestFacts_z_eq] >>
  `!j d. oEL j N.K.ctors = SOME d ==> IS_SOME (Env_findQ env d.name)` by
    metis_tac[IndSpec_K_ctors_stored] >>
  qabbrev_tac `arg = Expr_mkAppN (Expr_const c.name N.lsK)
      (IndSpec_classArgs SS N (ni + LENGTH CCc.fields + oo) ++ Expr_varsAt ni (LENGTH CCc.fields))` >>
  qabbrev_tac `rho = consList ihs (consList fs0 (consList os (consList ps (base L))))` >>
  `interp L MM phi rho arg = IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS ls N) i fs0` by
    (Cases_on `IndSpec_z SS ls` >> simp[IndSpec_ctorVal_def, IndSpec_KS_tagOf] >-
      (qabbrev_tac `X = IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` >>
       `interp L MM phi rho arg = appList L (M c.name (IndSpec_lsK SS ls N))
          (IndSpec_classArgsV L SS M ls N ps X ++ REVERSE fs0)` by
         (unabbrev_all_tac >> irule IndSpec_Reader_classCtorApp_read >> metis_tac[]) >>
       `M c.name (IndSpec_lsK SS ls N) = L.pt` by metis_tac[IndSpec_KS_ctorSet_eq_pt] >>
       simp[appList_pt]) >>
     qabbrev_tac `X = IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` >>
     `IndSpec_adm L SS ls X = X` by (unabbrev_all_tac >> metis_tac[IndSpec_fam_adm]) >>
     `IndSpec_ClassFits L SS M ls N X (\x. T) ps CCc.fields fs0` by
       (unabbrev_all_tac >>
        `IndSpec_FitsFields L SS M (MAP (valOf (IndSpec_recLparams SS) vals) SS.toIndBase.lparams)
          (IndSpec_Fam L SS M (MAP (valOf (IndSpec_recLparams SS) vals) SS.toIndBase.lparams) ps)
          ps (IndSpec_classFields SS N c.fields) (REVERSE ys)` by
          fs[IndSpec_classCtor_def] >>
        fs[IndSpec_classCtor_def] >> metis_tac[IndSpec_ClassFits_iff_FitsFields]) >>
     unabbrev_all_tac >> irule IndSpec_Reader_classCtorApp_eq >> metis_tac[]) >>
  `CC = Expr_mkAppN (Expr_bvar (ni + LENGTH CCc.fields + oo - 2)) [arg] /\ rhoc = rho` by
    (qunabbrev_tac `rho` >> qunabbrev_tac `arg` >> qunabbrev_tac `ihs` >>
     qunabbrev_tac `fs0` >> qunabbrev_tac `ni` >> qunabbrev_tac `CCc` >> qunabbrev_tac `oo` >>
     qpat_x_assum `IndSpec_minorTyK SS N c i = Expr_mkPis _ _` kall_tac >>
     qpat_x_assum `OPTION_MAP _ (piBodyV _ _ ys) = _` mp_tac >>
     simp[IndSpec_minorTyK_shape, piBodyV_mkPis, conclV_mkPis, conclV_mkAppN_bvar,
          IndSpec_length_fieldCtxAt]) >>
  qpat_x_assum `CC = _` SUBST_ALL_TAC >>
  qpat_x_assum `rhoc = _` SUBST_ALL_TAC >>
  simp[Expr_args_mkAppN, Expr_args_bvar] >>
  (* Reduce the read-back equation to the semantic iota equation. *)
  `Level_substVal phi (IndSpec_recLparams SS) (MAP Level_ofNat vals) = phi` by
    simp[Abbr`phi`, Level_substVal_ofNat] >>
  qpat_assum `IndLib L` (fn hi => qpat_assum `LevelOracle lo` (fn hl =>
    mp_tac (Q.SPECL [`env`, `SS`, `N`] (MATCH_MP IndSpec_rule1_coreB (CONJ hi hl))))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `M` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`phi`, `base L`, `MAP Level_ofNat vals`] mp_tac) >>
  impl_tac >- simp[IndSpec_rec1Info_def] >>
  disch_then (qspecl_then [`i`, `c`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ps`, `mins`, `minsK`, `fs0`, `m'`, `m1`] mp_tac) >>
  simp[IndSpec_rec1Info_def, Level_map_eval_ofNat, interp_instL,
       Abbr`MM`, Abbr`ls`, Abbr`CCc`] >>
  fs[Abbr`xs`, Abbr`fs0`, REVERSE_APPEND, APPEND_ASSOC] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED
