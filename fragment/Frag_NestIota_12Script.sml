Theory Frag_NestIota_12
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

(* Lean: Fragment.IndSpec.rec1Call_ok  NestIota.lean:1951 *)
Theorem IndSpec_rec1Call_ok:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !nF k fs minsK mins m1 m' ps. (LENGTH fs = nF) ==> (k < nF) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH
    mins = IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
    phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> L.Mem m'
    (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
    (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==> FitsVals L
    (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1; m'] (consList ps
    rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N)
    minsK ==> L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classAt L SS M (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps) ==> (WellDenoted L (IndSpec_M3N L SS M N)
    (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1; m'])
    (consList ps rho))) (Expr_mkAppN (Expr_const N.aux (IndSpec_recLvls SS)) ((Expr_varsAt (nF + IndSpec_oN SS
    N) (IndSpec_nP SS) ++ Expr_varsAt nF (IndSpec_oN SS N)) ++ [Expr_bvar ((nF - 1) - k)])) /\ (L.Mem (interp
    L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++
    mins) ++ [m1; m']) (consList ps rho))) (Expr_mkAppN (Expr_const N.aux (IndSpec_recLvls SS)) ((Expr_varsAt
    (nF + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt nF (IndSpec_oN SS N)) ++ [Expr_bvar ((nF - 1) -
    k)]))) (appList L m1 [IndSpec_fieldVal L fs k]) /\ (~(IndSpec_qv SS (Level_substVal phi
    (IndSpec_recLparams SS) us)) ==> (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
    SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho))) (Expr_mkAppN (Expr_const
    N.aux (IndSpec_recLvls SS)) ((Expr_varsAt (nF + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt nF
    (IndSpec_oN SS N)) ++ [Expr_bvar ((nF - 1) - k)])) = IndSpec_rec1Sem L SS M (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins := mins; minsK := minsK
    |> (IndSpec_fieldVal L fs k)))))
Proof
  strip_tac >> rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `LENGTH ((minsK ++ mins) ++ [m1; m']) = IndSpec_oN SS N` by
    (simp[IndSpec_oN_def] >> decide_tac) >>
  `MAP (Level_eval (Level_substVal phi (IndSpec_recLparams SS) us))
       (IndSpec_recLvls SS) = MAP (Level_eval phi) us` by
    metis_tac[IndSpec_recLvls_map_eval] >>
  `nF - 1 - k < LENGTH fs` by decide_tac >>
  `consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho))
       (nF - 1 - k) = IndSpec_fieldVal L fs k` by
    (simp[IndSpec_consList_getD, IndSpec_fieldVal_def] >> fs[]) >>
  `readEnv (IndSpec_nP SS) (shiftE (nF + IndSpec_oN SS N) 0
       (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) = ps` by
    (ONCE_REWRITE_TAC [GSYM consList_append] >>
     `LENGTH (fs ++ ((minsK ++ mins) ++ [m1; m'])) = nF + IndSpec_oN SS N` by
       (ONCE_REWRITE_TAC [LENGTH_APPEND] >> metis_tac[]) >>
     asm_simp_tac bool_ss [shiftE_consList', readEnv_consList]) >>
  `readEnv (IndSpec_oN SS N) (shiftE nF 0
       (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))) =
       (minsK ++ mins) ++ [m1; m']` by
    asm_simp_tac bool_ss [shiftE_consList', readEnv_consList] >>
  mp_tac IndSpec_rec1_app_mem >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`env`, `SS`, `N`] mp_tac) >>
  impl_tac >- simp[] >> disch_then (qspec_then `M` mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`phi`, `rho`, `us`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`ps`, `m1`, `m'`, `mins`, `minsK`, `IndSpec_fieldVal L fs k`] mp_tac) >>
  ntac 9 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  conj_tac >-
    (irule WellDenoted_mkAppN_of_spineOk >>
     simp[Excl "APPEND_ASSOC", GSYM APPEND_ASSOC, WellDenoted_const,
          interp_const, interp_varsAt, interp_bvar, REVERSE_APPEND] >>
     metis_tac[WellDenoted_bvar, Expr_wd_of_mem_varsAt]) >>
  simp[Excl "APPEND_ASSOC", GSYM APPEND_ASSOC, interp_mkAppN_appList,
       interp_const, interp_varsAt, interp_bvar, REVERSE_APPEND]
QED
