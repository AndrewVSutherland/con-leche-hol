Theory Frag_NestIota_11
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
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10

(* Lean: Fragment.IndSpec.recCall_okN  NestIota.lean:1803 *)
Theorem IndSpec_recCall_okN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !c k mt. (k <= LENGTH c.fields) ==> !es. (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams ((IndSpec_nP
    SS + k) + mt) e) ==> !ys fs minsK mins m1 m' ps. (LENGTH ys = mt) ==> (LENGTH fs = LENGTH c.fields) ==>
    (LENGTH minsK = NestInfo_nK N) ==> (LENGTH mins = IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))
    (base L) SS.toIndBase.params ps ==> L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L
    SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS
    N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1;
    m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal
    phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N)
    minsK ==> !last t. (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
    (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) last = t) ==>
    WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
    (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) last ==> (!e. MEM e es ==>
    WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
    (consList (IndSpec_earlier fs k) (consList ps rho))) e) ==> FitsVals L M (IndSpec_psi SS (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
    (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
    (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ==> L.Mem t (IndSpec_Fam L SS M (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals L SS M (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList
    (IndSpec_earlier fs k) (envP L ps))) es)) ==> (WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps
    rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) (((Expr_varsAt ((mt + LENGTH
    c.fields) + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_oN SS N)) ++
    MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_oN SS N) mt) es) ++ [last])) /\ ((appList L (consList ys
    (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho))) (((mt + LENGTH c.fields) +
    IndSpec_oN SS N) - 1)) (MAP (\e. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
    SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) (Expr_atCtx
    (LENGTH c.fields) k 0 (IndSpec_oN SS N) mt e)) es ++ [interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps
    rho)))) last]) = appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L
    ps))) es) ++ [t])) /\ (L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS)
    us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) (Expr_mkAppN
    (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) (((Expr_varsAt ((mt + LENGTH c.fields) + IndSpec_oN
    SS N) (IndSpec_nP SS) ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx (LENGTH
    c.fields) k 0 (IndSpec_oN SS N) mt) es) ++ [last]))) (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList
    (IndSpec_earlier fs k) (envP L ps))) es) ++ [t])) /\ (~(IndSpec_qv SS (Level_substVal phi
    (IndSpec_recLparams SS) us)) ==> (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
    SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho))))
    (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) (((Expr_varsAt ((mt + LENGTH c.fields)
    + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_oN SS N)) ++ MAP
    (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_oN SS N) mt) es) ++ [last])) = IndSpec_recSemN L SS M (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins :=
    mins; minsK := minsK |> (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) t)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `IndLib L` by fs[] >>
  `LevelOracle lo` by fs[] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `MAP (Level_eval (Level_substVal phi (IndSpec_recLparams SS) us))
     (IndSpec_recLvls SS) = MAP (Level_eval phi) us` by
    metis_tac[IndSpec_recLvls_map_eval] >>
  qabbrev_tac `vphi = Level_substVal phi (IndSpec_recLparams SS) us` >>
  qabbrev_tac `MM = IndSpec_M3N L SS M N` >>
  qabbrev_tac `extras = (minsK ++ mins) ++ [m1; m']` >>
  qabbrev_tac `rr = consList ys (consList fs (consList extras (consList ps rho)))` >>
  qabbrev_tac `oo = IndSpec_oN SS N` >>
  qabbrev_tac `nfld = LENGTH c.fields` >>
  qabbrev_tac `tr = Expr_atCtx nfld k 0 oo mt` >>
  qabbrev_tac `iss = IndSpec_idxVals L SS M (MAP vphi SS.toIndBase.lparams)
    (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es` >>
  `LENGTH extras = oo` by
    (unabbrev_all_tac >> simp[IndSpec_oN_def] >> intLib.ARITH_TAC) >>
  `rr (mt + nfld + oo - 1) = m'` by
    (`rr = consList (ys ++ fs ++ minsK ++ mins) (consList [m1; m'] (consList ps rho))` by
       (qunabbrev_tac `rr` >> qunabbrev_tac `extras` >> simp[consList_append]) >>
     `mt + nfld + oo - 1 = SUC 0 + LENGTH (ys ++ fs ++ minsK ++ mins)` by
       (qunabbrev_tac `oo` >> simp[IndSpec_oN_def] >> intLib.ARITH_TAC) >>
     qpat_x_assum `mt + nfld + oo - 1 = _` (fn th => PURE_REWRITE_TAC[th]) >>
     qpat_x_assum `rr = consList _ _` (fn th => PURE_REWRITE_TAC[th, consList_ge]) >>
     REWRITE_TAC[ONE, consList_def, cons_def]) >>
  `readEnv (IndSpec_nP SS) (shiftE (mt + nfld + oo) 0 rr) = ps` by
    (`rr = consList ((ys ++ fs) ++ extras) (consList ps rho)` by
       (qunabbrev_tac `rr` >> simp[consList_append]) >>
     `LENGTH ((ys ++ fs) ++ extras) = mt + nfld + oo` by simp[] >>
     simp[shiftE_consList', readEnv_consList]) >>
  `readEnv oo (shiftE (mt + nfld) 0 rr) = extras` by
    (`rr = consList (ys ++ fs) (consList extras (consList ps rho))` by
       (qunabbrev_tac `rr` >> simp[consList_append]) >>
     `LENGTH (ys ++ fs) = mt + nfld` by simp[] >>
     simp[shiftE_consList', readEnv_consList]) >>
  `!e. interp L MM vphi rr (tr e) =
       interp L MM vphi (consList ys (consList (IndSpec_earlier fs k) (consList ps rho))) e` by
    (gen_tac >>
     mp_tac (Q.SPECL [`MM`, `vphi`, `nfld`, `k`, `0`, `oo`, `mt`, `ys`, `[]`, `fs`, `extras`,
                       `ps`, `rho`, `e`] (UNDISCH (Q.SPEC `L` (GEN_ALL (INST_TYPE [Type.alpha |-> Type.mk_vartype "'V"] interp_atCtx))))) >>
     simp[Abbr`tr`, Abbr`rr`, consList_def, IndSpec_earlier_def] >> metis_tac[]) >>
  `!e. WellDenoted L MM vphi rr (tr e) <=>
       WellDenoted L MM vphi (consList ys (consList (IndSpec_earlier fs k) (consList ps rho))) e` by
    (gen_tac >>
     mp_tac (Q.INST [`L` |-> `L`, `M` |-> `MM`, `phi` |-> `vphi`, `nF` |-> `nfld`,
        `k` |-> `k`, `l` |-> `0`, `oo` |-> `oo`, `d` |-> `mt`, `ys` |-> `ys`, `ihs` |-> `[]`,
        `fs` |-> `fs`, `os` |-> `extras`, `ps` |-> `ps`, `rho` |-> `rho`, `e` |-> `e`]
        (INST_TYPE [Type.alpha |-> Type.mk_vartype "'V"] WellDenoted_atCtx)) >>
     simp[Abbr`tr`, Abbr`rr`, consList_def, IndSpec_earlier_def] >> metis_tac[]) >>
  `IndSpec_Reader L SS env M vphi (IndSpec_Fam L SS M) MM vphi` by
    (`IndSpec_Reader2 L env SS M vphi MM vphi` by
       (qunabbrev_tac `MM` >>
        mp_tac (Q.INST [`lo` |-> `lo`, `L` |-> `L`, `M` |-> `M`, `N` |-> `N`,
                        `SS` |-> `SS`, `env` |-> `env`] IndSpec_reader3N) >>
        impl_tac >- simp[] >> impl_tac >- simp[] >> impl_tac >- simp[] >>
        impl_tac >- simp[] >> disch_then (ACCEPT_TAC o Q.SPEC `vphi`)) >>
     fs[IndSpec_Reader2_def]) >>
  `!e. MEM e es ==> interp L MM vphi rr (tr e) =
      interp L M (IndSpec_psi SS (MAP vphi SS.toIndBase.lparams))
       (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) e` by
    (rpt strip_tac >>
     `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + mt) e` by metis_tac[] >>
     `IndSpec_nP SS + k + mt <= LENGTH (ys ++ IndSpec_earlier fs k) + LENGTH ps` by
       (simp[IndSpec_earlier_def, LENGTH_DROP] >> intLib.ARITH_TAC) >>
     mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`, `M` |-> `M`,
          `phi` |-> `vphi`, `FF` |-> `IndSpec_Fam L SS M`, `M'` |-> `MM`,
          `phi'` |-> `vphi`, `k` |-> `IndSpec_nP SS + k + mt`, `e` |-> `e`,
          `vs` |-> `ys ++ IndSpec_earlier fs k`, `ps` |-> `ps`, `rho` |-> `rho`]
        (INST_TYPE [Type.alpha |-> Type.mk_vartype "'V"] IndSpec_Reader_read)) >>
     ASM_REWRITE_TAC[] >> simp[consList_append]) >>
  qpat_x_assum `!e. interp L MM vphi rr (tr e) = _` kall_tac >>
  `MAP (\e. interp L MM vphi rr (tr e)) es = REVERSE iss` by
    (qunabbrev_tac `iss` >> PURE_REWRITE_TAC[IndSpec_idxVals_def, REVERSE_REVERSE] >>
     irule MAP_CONG >> simp[] >> rpt strip_tac >>
     qpat_x_assum `!e. MEM e es ==> interp L MM vphi rr (tr e) = _`
       (drule_then ACCEPT_TAC)) >>
  qpat_x_assum `!e. MEM e es ==> interp L MM vphi rr (tr e) = _` kall_tac >>
  qabbrev_tac `hdexp = Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)` >>
  qabbrev_tac `argexps = (((Expr_varsAt (mt + nfld + oo) (IndSpec_nP SS) ++
      Expr_varsAt (mt + nfld) oo) ++ MAP tr es) ++ [last])` >>
  qabbrev_tac `head = MM SS.toIndBase.recName (MAP (Level_eval phi) us)` >>
  qabbrev_tac `args = (((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++
      REVERSE iss) ++ [t])` >>
  `interp L MM vphi rr hdexp = head` by simp[Abbr`hdexp`, Abbr`head`, interp_const] >>
  `MAP (interp L MM vphi rr) argexps = args` by
    (qunabbrev_tac `argexps` >> qunabbrev_tac `args` >>
     simp[MAP_APPEND, MAP_MAP_o, combinTheory.o_DEF, interp_varsAt, Abbr`extras`,
          REVERSE_APPEND, APPEND_ASSOC]) >>
  mp_tac (Q.SPECL [`env`, `SS`, `N`] (UNDISCH (Q.SPECL [`L`, `lo`] (Q.GEN `L` (Q.GEN `lo` IndSpec_rec_app_memN))))) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.SPEC `M`) >>
  simp[] >> disch_then (mp_tac o Q.SPECL [`phi`, `rho`, `us`]) >>
  simp[] >> disch_then (mp_tac o Q.SPECL [`ps`, `m1`, `m'`, `mins`, `minsK`, `iss`, `t`]) >>
  simp[] >> strip_tac >>
  `WellDenoted L MM vphi rr hdexp` by simp[Abbr`hdexp`, WellDenoted_const] >>
  simp[interp_mkAppN_appList, GSYM ADD_ASSOC] >>
  irule WellDenoted_mkAppN_of_spineOk >> simp[] >>
  rpt strip_tac >> fs[Abbr`argexps`, MEM_APPEND, MEM_MAP] >>
  metis_tac[Expr_wd_of_mem_varsAt]
QED
