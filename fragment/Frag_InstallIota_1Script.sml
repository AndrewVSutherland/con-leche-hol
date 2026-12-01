Theory Frag_InstallIota_1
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

(* Lean: Fragment.Expr.instL_mkAppN  InstallIota.lean:47 *)
Theorem Expr_instL_mkAppN:
  !ps ls f args.
    Expr_instL ps ls (Expr_mkAppN f args) =
    Expr_mkAppN (Expr_instL ps ls f) (MAP (\x. Expr_instL ps ls x) args)
Proof
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >>
  fs[Expr_mkAppN_def,Expr_instL_def]
QED

(* Lean: Fragment.Expr.wd_of_mem_varsAt  InstallIota.lean:59 *)
Theorem Expr_wd_of_mem_varsAt:
  !(L : 'V lib) M phi rho oo n a.
    IndLib L ==> MEM a (Expr_varsAt oo n) ==> WellDenoted L M phi rho a
Proof
  simp[Expr_varsAt_def,MEM_MAP,WellDenoted_def] >> metis_tac[WellDenoted_def]
QED

(* Lean: Fragment.Level.substVal_cons_of_ne  InstallIota.lean:67 *)
Theorem Level_substVal_cons_of_ne:
  !phi p n. n <> p ==> !ps l ls.
    Level_substVal phi (p :: ps) (l :: ls) n = Level_substVal phi ps ls n
Proof
  simp[Level_substVal_def,Level_lookupLevel_def,ALOOKUP_def] >> metis_tac[]
QED

(* Lean: Fragment.CtxWD_liftCtx_atCtx  InstallIota.lean:76 *)
Theorem CtxWD_liftCtx_atCtx:
  !(L : 'V lib) M phi nF k l oo ihs fs os ps rho.
    IndLib L ==> LENGTH ihs = l ==> LENGTH fs = nF ==> LENGTH os = oo ==>
    k <= nF ==> !Gamma.
    (CtxWD L M phi (consList ihs (consList fs (consList os (consList ps rho))))
       (Expr_liftCtx (\t TT. Expr_atCtx nF k l oo t TT) Gamma) <=>
     CtxWD L M phi (consList (DROP (nF - k) fs) (consList ps rho)) Gamma)
Proof
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  Induct >- simp[Expr_liftCtx_def,CtxWD_def] >>
  simp[Expr_liftCtx_def,CtxWD_cons,FitsVals_liftCtx_atCtx] >>
  TRY gen_tac >>
  `!vs. FitsVals L M phi (consList (DROP (nF - k) fs) (consList ps rho)) Gamma vs ==>
        LENGTH vs = LENGTH Gamma` by metis_tac[FitsVals_length] >>
  metis_tac[interp_atCtx,WellDenoted_atCtx]
QED

(* Lean: Fragment.IndSpec.recLparams_nodup  InstallIota.lean:104 *)
Theorem IndSpec_recLparams_nodup:
  !env SS. IndSpec_Scoped SS env ==> ALL_DISTINCT (IndSpec_recLparams SS)
Proof
  rw[IndSpec_recLparams_def] >> Cases_on `SS.toIndBase.large` >>
  fs[IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.lparams_map_substVal_rec  InstallIota.lean:111 *)
Theorem IndSpec_lparams_map_substVal_rec:
  !env SS. IndSpec_Scoped SS env ==> !phi us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH
      SS.toIndBase.lparams) us)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT SS.toIndBase.lparams` by fs[IndSpec_Scoped_def] >>
  Cases_on `SS.toIndBase.large` >> fs[IndSpec_recLparams_def]
  >- (Cases_on `us` >> fs[] >>
      `~MEM SS.toIndBase.elim SS.toIndBase.lparams` by fs[IndSpec_Scoped_def] >>
      `MAP (Level_substVal phi SS.toIndBase.lparams t) SS.toIndBase.lparams =
       MAP (Level_eval phi) t` by metis_tac[map_substVal_eq] >>
      simp[GSYM ADD1] >> pop_assum (SUBST1_TAC o SYM) >>
      simp[MAP_EQ_f] >> metis_tac[Level_substVal_cons_of_ne]) >>
  metis_tac[map_substVal_eq]
QED

(* Lean: Fragment.IndSpec.recLvls_map_eval  InstallIota.lean:133 *)
Theorem IndSpec_recLvls_map_eval:
  !env SS. IndSpec_Scoped SS env ==> !phi us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    MAP (Level_eval (Level_substVal phi (IndSpec_recLparams SS) us)) (IndSpec_recLvls SS) = MAP (Level_eval phi) us
Proof
  simp[IndSpec_recLvls_def,MAP_MAP_o,o_DEF,Level_eval_def] >>
  simp[ETA_AX] >> metis_tac[IndSpec_recLparams_nodup,map_substVal_eq]
QED

(* Lean: Fragment.IndSpec.block_valuation_eq  InstallIota.lean:142 *)
Theorem IndSpec_block_valuation_eq:
  !env SS. IndSpec_Scoped SS env ==> !phi us usj.
    LENGTH us = LENGTH (IndSpec_recLparams SS) ==> LENGTH usj = LENGTH SS.toIndBase.lparams ==>
    MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us) ==>
    MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams = MAP (Level_substVal phi (IndSpec_recLparams SS)
      us) SS.toIndBase.lparams
Proof
  rpt strip_tac >>
  `ALL_DISTINCT SS.toIndBase.lparams` by fs[IndSpec_Scoped_def] >>
  metis_tac[map_substVal_eq,IndSpec_lparams_map_substVal_rec]
QED

(* Lean: Fragment.IndSpec.Reader.fibre_univ_zero  InstallIota.lean:154 *)
Theorem IndSpec_Reader_fibre_univ_zero:
  !(L : 'V lib) env SS M M' phi phi'.
    IndLib L ==> IndSpec_Scoped SS env ==>
    IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==>
    IndSpec_qv SS phi' ==> !ps m' iss t rho.
    LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    L.Mem m' (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
    L.Mem t (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss) ==>
    L.Mem (appList L m' (REVERSE iss ++ [t])) (L.univv 0)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `LENGTH iss = IndSpec_nI SS` by (simp[IndSpec_nI_def] >> metis_tac[FitsVals_length]) >>
  drule_all_then (qspec_then `rho` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])))
    IndSpec_Reader_read_motiveTy >>
  qpat_assum `LENGTH iss = IndSpec_nI SS` (fn h =>
    drule_all_then (assume_tac o REWRITE_RULE [MATCH_MP readEnv_consList h] o BETA_RULE)
      appList_mem_of_piCtx) >>
  drule_all SetLib_app_mem_piV >>
  fs[IndSpec_q_holds,SetLib_mem_typeU_zero,appList_def,FOLDL_APPEND]
QED

(* Lean: Fragment.IndSpec.recSet_eq  InstallIota.lean:179 *)
Theorem IndSpec_recSet_eq:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us) =
    lamCtx L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recCtx SS) (\rho'.
      if IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) then L.pt
      else IndSpec_recSem L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
        (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 rho'))
        (rho' (1 + IndSpec_nI SS + IndSpec_n SS))
        (readEnv (IndSpec_n SS) (shiftE (1 + IndSpec_nI SS) 0 rho'))
        (readEnv (IndSpec_nI SS) (shiftE 1 0 rho')) (rho' 0))
Proof
  rpt strip_tac >>
  qabbrev_tac `vr = Level_substVal phi (IndSpec_recLparams SS) us` >>
  qabbrev_tac `vl = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) us)` >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_RecAgree vl vr SS` by (unabbrev_all_tac >> metis_tac[IndSpec_recAgree_of]) >>
  `MAP vl SS.toIndBase.lparams = MAP vr SS.toIndBase.lparams` by
    (unabbrev_all_tac >> metis_tac[IndSpec_block_levels_eq]) >>
  `!n. MEM n SS.toIndBase.lparams ==> vl n = vr n` by
    (unabbrev_all_tac >> metis_tac[IndSpec_recVal_agree,IndSpec_lparams_sub_recLparams]) >>
  `IndSpec_Reader2 L env SS M vr (IndSpec_M3 L SS M) vr` by
    metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader2 L env SS M vr (IndSpec_M2 L SS M) vl` by
    metis_tac[IndSpec_reader2] >>
  `!c. MEM c SS.toIndBase.ctors ==> !ps. LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP vr SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    CtxWD L (IndSpec_M3 L SS M) vr (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    (rpt strip_tac >>
     `WellDenoted L (IndSpec_M3 L SS M) vr rho (IndSpec_ctorType SS c)` by metis_tac[IndSpec_wd_ctorType] >>
     `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) vr rho (IndSpec_ctorType SS c))` by metis_tac[IndSpec_ty_ctorType] >>
     `IndSpec_NestFit L SS M vr` by metis_tac[IndSpec_NestFit_of_plain] >>
     `IndSpec_Reader L SS env M vr (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) vr` by fs[IndSpec_Reader2_def] >>
     drule_all IndSpec_Reader_idxFit_of_wd >> simp[]) >>
  `CtxAgree L (IndSpec_M2 L SS M) (IndSpec_M3 L SS M) vl vr (base L) rho (IndSpec_recCtx SS)` by
    (drule_all IndSpec_Reader2_agree_recCtx >> simp[]) >>
  simp[IndSpec_M3_def,IndSpec_recSet_def,GSYM IndSpec_recCtx_def,GSYM (ASSUME ``Abbrev (vl = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) us))`` |> REWRITE_RULE [markerTheory.Abbrev_def])] >>
  `IndSpec_qv SS vl = IndSpec_qv SS vr` by metis_tac[IndSpec_RecAgree_q_holds] >>
  simp[] >> irule lamCtx_congr2 >> simp[] >>
  rpt strip_tac >> drule_all_then strip_assume_tac IndSpec_fits_recCtx_split >>
  gvs[] >> simp[REWRITE_RULE [numLib.DECIDE ``1 + a + b + 1 = b + (a + 2)``,
                    numLib.DECIDE ``1 + a + b = b + (a + 1)``,
                    numLib.DECIDE ``1 + a = a + 1``] IndSpec_recF_read]
QED

(* Lean: Fragment.IndSpec.rec_app_mem  InstallIota.lean:216 *)
Theorem IndSpec_rec_app_mem:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    !ps m' mins iss t. LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps ==>
    L.Mem m' (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==>
    LENGTH mins = IndSpec_n SS ==>
    FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho))
      (IndSpec_minorsCtx SS) mins ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps)
      SS.toIndBase.indices iss ==>
    L.Mem t (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps iss) ==>
    FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recCtx SS) (t :: (iss ++ mins
      ++ [m'] ++ ps)) /\
    L.Mem (appList L (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins
      ++ REVERSE iss ++ [t])) (appList L m' (REVERSE iss ++ [t])) /\
    SpineOk L (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins ++
      REVERSE iss ++ [t]) /\
    (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==> appList L (IndSpec_M3 L SS M SS.toIndBase.recName
      (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE iss ++ [t]) = IndSpec_recSem L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps m' mins iss t)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  qabbrev_tac `vr = Level_substVal phi (IndSpec_recLparams SS) us` >>
  `IndSpec_Reader2 L env SS M vr (IndSpec_M3 L SS M) vr` by metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader L SS env M vr (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) vr` by fs[IndSpec_Reader2_def] >>
  `LENGTH iss = IndSpec_nI SS` by (simp[IndSpec_nI_def] >> metis_tac[FitsVals_length]) >>
  `FitsVals L (IndSpec_M3 L SS M) vr rho (IndSpec_recCtx SS) (t :: (iss ++ mins ++ [m'] ++ ps))` by
    (drule_all IndSpec_Reader_fits_recCtx_iff >> strip_tac >> fs[]) >>
  qabbrev_tac `vs = t :: (iss ++ mins ++ [m'] ++ ps)` >>
  `REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE iss ++ [t] = REVERSE vs` by
    simp[Abbr`vs`,REVERSE_APPEND] >>
  simp[] >>
  `IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us) = IndSpec_recSet L SS M (MAP (Level_eval phi) us)` by simp[IndSpec_M3_def] >>
  `L.Mem (IndSpec_recSet L SS M (MAP (Level_eval phi) us))
    (interp L (IndSpec_M3 L SS M) vr rho (IndSpec_recType SS))` by
    (unabbrev_all_tac >> metis_tac[IndSpec_recSet_mem]) >>
  `WellDenoted L (IndSpec_M3 L SS M) vr rho (IndSpec_recType SS)` by metis_tac[IndSpec_wd_recType] >>
  qpat_assum `SetLib L` (fn h =>
    RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [IndSpec_recType_eq,MATCH_MP interp_mkPis h,MATCH_MP WellDenoted_mkPis h])) >>
  `CtxTy L (IndSpec_M3 L SS M) vr rho (IndSpec_recCtx SS)` by
    (drule_then irule CtxWD_ty >> fs[]) >>
  conj_tac
  >- (asm_rewrite_tac[] >> drule_all appList_mem_of_piCtx >>
      simp[Abbr`vs`,SIMP_RULE (srw_ss()) [] IndSpec_read_recBody]) >>
  conj_tac
  >- (asm_rewrite_tac[] >> drule_all spineOk_of_piCtx >> simp[]) >>
  strip_tac >>
  drule_all IndSpec_recSet_eq >> disch_then (qspecl_then [`phi`, `rho`] mp_tac) >>
  simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (vr = Level_substVal phi (IndSpec_recLparams SS) us)``))] >>
  disch_then (fn th => rewrite_tac[th]) >>
  drule_all appList_lamCtx >>
  disch_then (fn th => rewrite_tac[th]) >>
  simp[Abbr`vs`,REWRITE_RULE [numLib.DECIDE ``1 + a + b + 1 = b + (a + 2)``,
                    numLib.DECIDE ``1 + a + b = b + (a + 1)``,
                    numLib.DECIDE ``1 + a = a + 1``] IndSpec_recF_read]
QED

(* Lean: Fragment.IndSpec.ctor_app  InstallIota.lean:270 *)
Theorem IndSpec_ctor_app:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho usj. LENGTH usj = LENGTH SS.toIndBase.lparams ==>
    !j c. oEL j SS.toIndBase.ctors = SOME c ==>
    !ps fs. LENGTH ps = IndSpec_nP SS ==> LENGTH fs = LENGTH c.fields ==>
    TeleFitV L (IndSpec_M3 L SS M) (Level_substVal phi SS.toIndBase.lparams usj) rho (IndSpec_ctorType SS c) (REVERSE ps ++ REVERSE fs) ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps /\
    IndSpec_FitsFields L SS M (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) (IndSpec_Fam L SS M
      (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) ps) ps c.fields fs /\
    appList L (IndSpec_M3 L SS M c.name (MAP (Level_eval phi) usj)) (REVERSE ps ++ REVERSE fs) =
    IndSpec_ctorVal L SS (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) j fs
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `MEM c SS.toIndBase.ctors` by (fs[oEL_THM,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_NoRecDep SS` by fs[IndSpec_NoRecDep_def,IndSpec_Scoped_def] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    fs[IndSpec_Scoped_def] >>
  qabbrev_tac `vr = Level_substVal phi SS.toIndBase.lparams usj` >>
  qabbrev_tac `ls = MAP vr SS.toIndBase.lparams` >>
  `IndSpec_Reader2 L env SS M vr (IndSpec_M3 L SS M) vr` by metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader L SS env M vr (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) vr` by fs[IndSpec_Reader2_def] >>
  `IndSpec_Reader L SS env M vr (IndSpec_Fam L SS M) (IndSpec_M1 L SS M) (IndSpec_psi SS ls)` by
    (simp[Abbr`ls`] >> metis_tac[IndSpec_reader1]) >>
  `LENGTH fs = LENGTH (IndSpec_fieldCtx SS c.fields)` by simp[IndSpec_length_fieldCtx] >>
  `LENGTH ps = LENGTH SS.toIndBase.params` by fs[IndSpec_nP_def] >>
  `LENGTH (REVERSE (fs ++ ps)) = LENGTH (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by simp[] >>
  `REVERSE ps ++ REVERSE fs = REVERSE (fs ++ ps)` by simp[REVERSE_APPEND] >>
  `FitsVals L (IndSpec_M3 L SS M) vr rho SS.toIndBase.params ps /\
   FitsVals L (IndSpec_M3 L SS M) vr (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs` by
    (qpat_x_assum `TeleFitV _ _ _ _ _ _` mp_tac >>
     asm_rewrite_tac[IndSpec_ctorType_def] >>
     qpat_assum `SetLib L` (fn h =>
       qpat_assum `LENGTH (REVERSE (fs ++ ps)) = _` (fn hlen =>
         simp[MATCH_MP (SPEC_ALL (MATCH_MP TeleFitV_mkPis h)) hlen,
              FitsVals_append,REVERSE_REVERSE]))) >>
  `FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps` by
    (qpat_x_assum `IndSpec_Reader L SS env M vr _ (IndSpec_M1 L SS M) _` kall_tac >>
     drule_all IndSpec_Reader_fits_params >> simp[Abbr`ls`] >> metis_tac[]) >>
  `WellDenoted L (IndSpec_M3 L SS M) vr rho (IndSpec_ctorType SS c)` by metis_tac[IndSpec_wd_ctorType] >>
  `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) vr rho (IndSpec_ctorType SS c))` by metis_tac[IndSpec_ty_ctorType] >>
  `IndSpec_NestFit L SS M vr` by metis_tac[IndSpec_NestFit_of_plain] >>
  `CtxWD L (IndSpec_M3 L SS M) vr (consList ps rho) (IndSpec_fieldCtx SS c.fields) /\
   (!ws. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields ws ==>
     !k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
        IndSpec_IdxFitAt L SS M vr ps (IndSpec_earlier ws k) f)` by
    (qpat_x_assum `Abbrev (ls = _)` (SUBST_ALL_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     drule_all IndSpec_Reader_idxFit_of_wd >> metis_tac[]) >>
  `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
    (qpat_x_assum `Abbrev (ls = _)` (SUBST_ALL_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     drule_all IndSpec_Reader_fits_fieldCtx >> metis_tac[]) >>
  simp[] >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps` by
    (qpat_x_assum `IndSpec_Reader L SS env M vr _ (IndSpec_M3 L SS M) _` kall_tac >>
     drule_all IndSpec_Reader_fits_params >> simp[Abbr`ls`] >> metis_tac[]) >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS ls) (consList ps (base L)) (IndSpec_fieldCtx SS c.fields) fs` by
    (qpat_x_assum `Abbrev (ls = _)` (SUBST_ALL_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     qpat_x_assum `IndSpec_Reader L SS env M vr _ (IndSpec_M3 L SS M) _` kall_tac >>
     `!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
        IndSpec_IdxFitAt L SS M vr ps (IndSpec_earlier fs k) f` by metis_tac[] >>
     drule_all IndSpec_Reader_fits_fieldCtx_of_idx >> simp[]) >>
  `IndSpec_M3 L SS M c.name (MAP (Level_eval phi) usj) = IndSpec_ctorSet L SS M (MAP (Level_eval phi) usj) j c` by
    fs[IndSpec_Reader2_def] >>
  `MAP (Level_eval phi) usj = ls` by
    (unabbrev_all_tac >> metis_tac[IndSpec_lparams_map_substVal]) >>
  simp[IndSpec_ctorSet_def,appList_lamCtx,FitsVals_append,consList_append,readEnv_consList]
QED
