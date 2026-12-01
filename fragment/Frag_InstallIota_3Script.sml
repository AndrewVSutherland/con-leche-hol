Theory Frag_InstallIota_3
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2

(* Lean: Fragment.IndSpec.recCall_ok  InstallIota.lean:365 *)
Theorem IndSpec_recCall_ok:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    !c k mt. k <= LENGTH c.fields ==>
    !es. (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + mt) e) ==>
    !ys fs mins m' ps.
    LENGTH ys = mt ==> LENGTH fs = LENGTH c.fields ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps ==>
    L.Mem m' (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==>
    FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho))
      (IndSpec_minorsCtx SS) mins ==>
    !last t.
    interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList (mins ++
      [m']) (consList ps rho)))) last = t ==>
    WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList
      (mins ++ [m']) (consList ps rho)))) last ==>
    (!e. MEM e es ==> WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
      (consList (IndSpec_earlier fs k) (consList ps rho))) e) ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps)
      SS.toIndBase.indices (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
      (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ==>
    L.Mem t (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps
      (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys
      (consList (IndSpec_earlier fs k) (envP L ps))) es)) ==>
    WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList
      (mins ++ [m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
    (Expr_varsAt (mt + LENGTH c.fields + IndSpec_n SS + 1) (IndSpec_nP SS) ++
     [Expr_bvar (mt + LENGTH c.fields + IndSpec_n SS)] ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_n SS) ++
     MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) es ++ [last])) /\
    appList L ((consList ys (consList fs (consList (mins ++ [m']) (consList ps rho)))) (mt + LENGTH c.fields + IndSpec_n SS))
      (MAP (\e. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs
        (consList (mins ++ [m']) (consList ps rho)))) (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt e)) es ++
        [interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList
        (mins ++ [m']) (consList ps rho)))) last]) = appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi
        (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++
        [t]) /\
    L.Mem (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList
      (mins ++ [m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
    (Expr_varsAt (mt + LENGTH c.fields + IndSpec_n SS + 1) (IndSpec_nP SS) ++
     [Expr_bvar (mt + LENGTH c.fields + IndSpec_n SS)] ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_n SS) ++
     MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) es ++ [last]))) (appList L m' (REVERSE (IndSpec_idxVals L
       SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList
       (IndSpec_earlier fs k) (envP L ps))) es) ++ [t])) /\
    (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==>
      interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList (mins
        ++ [m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
    (Expr_varsAt (mt + LENGTH c.fields + IndSpec_n SS + 1) (IndSpec_nP SS) ++
     [Expr_bvar (mt + LENGTH c.fields + IndSpec_n SS)] ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_n SS) ++
     MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) es ++ [last])) = IndSpec_recSem L SS M (MAP (Level_substVal
       phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps m' mins (IndSpec_idxVals L SS M (MAP (Level_substVal phi
       (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) t)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `MAP (Level_eval (Level_substVal phi (IndSpec_recLparams SS) us)) (IndSpec_recLvls SS) = MAP (Level_eval phi) us`
    by metis_tac[IndSpec_recLvls_map_eval] >>
  `IndSpec_Reader L SS env M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_Fam L SS M) (IndSpec_M3 L SS M)
    (Level_substVal phi (IndSpec_recLparams SS) us)`
    by metis_tac[IndSpec_reader3, IndSpec_Reader2_def] >>
  `LENGTH (mins ++ [m']) = IndSpec_n SS + 1` by simp[] >>
  (* Reconstruct the motive, parameter and minor slots. *)
  `(consList ys (consList fs (consList (mins ++ [m']) (consList ps rho)))) (mt + LENGTH c.fields + IndSpec_n SS) = m'`
    by (
    qspecl_then [`ys ++ fs ++ mins`, `cons m' (consList ps rho)`, `0`] mp_tac consList_ge >>
    PURE_REWRITE_TAC [LENGTH_APPEND, consList_append, consList_def, cons_def, ADD_CLAUSES] >>
    ASM_REWRITE_TAC [ADD_ASSOC]) >>
  `readEnv (IndSpec_nP SS) (shiftE (mt + LENGTH c.fields + IndSpec_n SS + 1) 0 (consList ys (consList fs (consList
    (mins ++ [m']) (consList ps rho))))) = ps` by (
    `shiftE (mt + LENGTH c.fields + IndSpec_n SS + 1) 0 (consList (ys ++ fs ++ (mins ++ [m'])) (consList ps rho)) =
      consList ps rho`
      by (irule shiftE_consList' >> simp[] >> decide_tac) >>
    pop_assum mp_tac >> PURE_REWRITE_TAC [consList_append] >>
    simp[readEnv_consList]) >>
  `readEnv (IndSpec_n SS) (shiftE (mt + LENGTH c.fields) 0 (consList ys (consList fs (consList (mins ++ [m'])
    (consList ps rho))))) = mins` by (
    `shiftE (mt + LENGTH c.fields) 0 (consList (ys ++ fs) (consList (mins ++ [m']) (consList ps rho))) =
       consList (mins ++ [m']) (consList ps rho)` by (irule shiftE_consList' >> simp[]) >>
    pop_assum mp_tac >> PURE_REWRITE_TAC [consList_append] >>
    simp[readEnv_consList]) >>
  (* Transport the index expressions to their original frame and read them. *)
  `!e. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs
    (consList (mins ++ [m']) (consList ps rho)))) ((Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) e) =
       interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList
         (IndSpec_earlier fs k) (consList ps rho))) e`
    by (gen_tac >>
        simp[IndSpec_earlier_def] >>
        irule (SIMP_RULE (srw_ss()) [consList_nil]
          (DISCH_ALL (Q.INST [`ihs` |-> `[]`] (SPEC_ALL (UNDISCH interp_atCtx))))) >>
        simp[]) >>
  `!e. MEM e es ==> interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
    (consList (IndSpec_earlier fs k) (consList ps rho))) e =
       interp L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))
         (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) e`
    by (rpt strip_tac >>
        Q.ISPECL_THEN [`L`, `SS`, `env`, `M`, `(Level_substVal phi (IndSpec_recLparams SS) us)`, `IndSpec_Fam L SS M`,
          `(IndSpec_M3 L SS M)`, `(Level_substVal phi (IndSpec_recLparams SS) us)`,
          `IndSpec_nP SS + k + mt`, `e`, `ys ++ IndSpec_earlier fs k`, `ps`, `rho`] mp_tac
          (Q.GENL [`L`, `SS`, `env`, `M`, `phi`, `FF`, `M'`, `phi'`, `k`, `e`, `vs`, `ps`, `rho`]
             IndSpec_Reader_read) >>
        PURE_REWRITE_TAC [consList_append] >>
        `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + mt) e` by metis_tac[] >>
        simp[IndSpec_earlier_def] >> decide_tac) >>
  `MAP (\e. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs
    (consList (mins ++ [m']) (consList ps rho)))) ((Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) e)) es =
    REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
    (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es)`
    by (simp[IndSpec_idxVals_def] >> irule MAP_CONG >> simp[]) >>
  `MAP (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs
    (consList (mins ++ [m']) (consList ps rho))))) (Expr_varsAt (mt + LENGTH c.fields + IndSpec_n SS + 1) (IndSpec_nP
    SS) ++ [Expr_bvar (mt + LENGTH c.fields + IndSpec_n SS)] ++ Expr_varsAt (mt + LENGTH c.fields) (IndSpec_n SS) ++
    MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) es ++ [last]) = (REVERSE ps ++ [m'] ++ REVERSE mins
    ++ REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
    (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++ [t])`
    by (PURE_REWRITE_TAC [MAP_APPEND, MAP, MAP_MAP_o, combinTheory.o_DEF, interp_def] >>
        BETA_TAC >> ASM_REWRITE_TAC [] >> simp[interp_varsAt]) >>
  (* The semantic recursor spine supplies membership and its graph value. *)
  `FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recCtx SS) (t ::
    ((IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys
    (consList (IndSpec_earlier fs k) (envP L ps))) es) ++ mins ++ [m'] ++ ps)) /\
   L.Mem (appList L (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE
     mins ++ REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
     SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++ [t])) (appList L m'
     (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
     (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++ [t])) /\
   SpineOk L (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins ++
     REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
     (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++ [t]) /\
   (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==> appList L (IndSpec_M3 L SS M
     SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE (IndSpec_idxVals L
     SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList
     (IndSpec_earlier fs k) (envP L ps))) es) ++ [t]) = IndSpec_recSem L SS M (MAP (Level_substVal phi
     (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps m' mins (IndSpec_idxVals L SS M (MAP (Level_substVal phi
     (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es)
     t)`
    by (irule IndSpec_rec_app_mem >> metis_tac[]) >>
  `!e. MEM e es ==> WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
    (consList fs (consList (mins ++ [m']) (consList ps rho)))) ((Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1)
    mt) e)` by (
    rpt strip_tac >>
    `WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs
      (consList (mins ++ [m']) (consList ps rho)))) ((Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) mt) e) <=>
     WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList
       (IndSpec_earlier fs k) (consList ps rho))) e`
      by (`DROP (LENGTH c.fields - k) fs = IndSpec_earlier fs k` by simp[IndSpec_earlier_def] >>
          Q.ISPECL_THEN [`L`, `ys`, `mt`, `[]:'V list`, `0`, `fs`, `LENGTH c.fields`, `mins ++ [m']`,
            `IndSpec_n SS + 1`, `k`, `(IndSpec_M3 L SS M)`, `(Level_substVal phi (IndSpec_recLparams SS) us)`, `ps`,
              `rho`, `e`] mp_tac
            (Q.GENL [`L`, `ys`, `d`, `ihs`, `l`, `fs`, `nF`, `os`, `oo`, `k`, `M`, `phi`, `ps`, `rho`, `e`]
                WellDenoted_atCtx) >>
          ASM_REWRITE_TAC [consList_nil, LENGTH]) >> metis_tac[]) >>
  conj_tac >- (
    irule WellDenoted_mkAppN_of_spineOk >>
    simp[WellDenoted_const, WellDenoted_bvar, interp_def] >>
    rw[MEM_APPEND, MEM_MAP] >> gvs[] >> metis_tac[Expr_wd_of_mem_varsAt, WellDenoted_bvar]) >>
  simp[interp_mkAppN_appList, interp_def]
QED
