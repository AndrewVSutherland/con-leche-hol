Theory Frag_NestIota_9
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
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8


local
  fun ni_spec th args =
    UNDISCH_ALL (foldl (fn (q,t) => Q.SPEC q (UNDISCH_ALL t)) th args)
  fun ni_use th args k =
    ASSUM_LIST (fn hs =>
      let val t = ni_spec th args
          handle HOL_ERR e => raise Fail (#message e ^ ": " ^ term_to_string (concl th)) in
        case List.find (fn h => not (List.exists (fn a => aconv (concl a) h) hs)) (hyp t) of
          NONE => k t
        | SOME h => raise Fail ("Missing premise: " ^ term_to_string h)
      end)
  val ni_lam = ho_match_mp_tac (REWRITE_RULE[AND_IMP_INTRO]
     (MATCH_MP lamCtx_mem_piCtx_if (ASSUME ``IndLib (L : 'V lib)``)))
  val ni_intro = rpt (gen_tac ORELSE disch_tac) >>
    qpat_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
    `SetLib L` by fs[IndLib_def,UnivLib_def]
  val ni_env = [`env`,`SS`,`N`,`M`]
  val ni_r = `Level_substVal phi (IndSpec_recLparams SS) lsr`
  val ni_m = `IndSpec_M3N L SS M N`
  val ni_reader =
    `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
    ni_use IndSpec_reader3N [ni_r]
      (strip_assume_tac o REWRITE_RULE[IndSpec_Reader2_def])
in
(* Lean: Fragment.IndSpec.recSetN_mem  NestIota.lean:1381 *)
Theorem IndSpec_recSetN_mem:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho lsr. (LENGTH lsr = LENGTH (IndSpec_recLparams SS)) ==>
  L.Mem (IndSpec_recSetN L SS M N (MAP (Level_eval phi) lsr)) (interp L (IndSpec_M3N L SS M N) (Level_substVal
    phi (IndSpec_recLparams SS) lsr) rho (IndSpec_recTypeN SS N))
Proof
  ni_intro >> ni_reader >>
  ni_use IndSpec_wd_recTypeN [ni_r,`rho`]
    (strip_assume_tac o SIMP_RULE bool_ss [ASSUME ``SetLib (L : 'V lib)``,
       IndSpec_recTypeN_eq,WellDenoted_mkPis]) >>
  `SS.toIndBase.recName <> N.aux` by metis_tac[IndSpec_OkN_rec_ne_aux] >>

  ni_use IndSpec_recSetN_eq (ni_env @ [`phi`,`rho`,`lsr`])
    (fn th => rewrite_tac [CONV_RULE (LAND_CONV (SIMP_CONV bool_ss [IndSpec_M3N_def,ASSUME ``SS.toIndBase.recName <> N.aux``])) th]) >>
  ASM_SIMP_TAC bool_ss [IndSpec_recTypeN_eq,interp_mkPis] >>
  ni_lam >>
  rpt conj_tac >>
  (rpt (gen_tac ORELSE disch_tac) >>
    ni_use IndSpec_fits_recCtxN_split [`SS`,`L`,ni_m,ni_r,`N`,`rho`,`vs`]
      (Q.X_CHOOSE_THEN `tt` (Q.X_CHOOSE_THEN `iss` (Q.X_CHOOSE_THEN `minsK`
       (Q.X_CHOOSE_THEN `mins` (Q.X_CHOOSE_THEN `m1` (Q.X_CHOOSE_THEN `mot`
       (Q.X_CHOOSE_THEN `ps` strip_assume_tac))))))) >>
    qpat_x_assum `(vs : 'V list) = _` SUBST_ALL_TAC >>
    ni_use IndSpec_Reader_fits_recCtxN_iff
      ([`SS`,`N`,`L`,`M`,ni_r,`env`,ni_m,ni_r,`rho`,`tt`,`iss`,`minsK`,`mins`,`m1`,`mot`,`ps`])
      (fn th => FIRST_ASSUM (fn h => STRIP_ASSUME_TAC (EQ_MP th h))) >>
    `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) lsr)
      rho SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params] >>
    ni_use IndSpec_wd_extrasN_of_recCtxN [`SS`,`N`,ni_m,ni_r,`rho`,`ps`] assume_tac >>
    ni_use IndSpec_recs_typed (ni_env @ [ni_r,`rho`,`ps`,`m1`,`mot`,`mins`,`minsK`])
      strip_assume_tac >>
    ni_use IndSpec_read_recBodyN [`SS`,ni_m,ni_r,`N`,`tt`,`iss`,`minsK`,`mins`,`m1`,`mot`,`ps`,`rho`] (fn th => rewrite_tac[th]))
  >- (ni_use IndSpec_recFN_read [`SS`,`M`,`MAP (Level_substVal phi (IndSpec_recLparams SS) lsr) SS.toIndBase.lparams`,`N`,`tt`,`iss`,`minsK`,`mins`,`m1`,`mot`,`ps`,`rho`] (fn th => rewrite_tac[th]) >>
      metis_tac[])
  >- (`L.Mem L.pt L.one` by fs[SetLib_def] >> metis_tac[])
  >- metis_tac[]
QED

(* Lean: Fragment.IndSpec.rec1Set_mem  NestIota.lean:1419 *)
Theorem IndSpec_rec1Set_mem:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho lsr. (LENGTH lsr = LENGTH (IndSpec_recLparams SS)) ==>
  L.Mem (IndSpec_rec1Set L SS M N (MAP (Level_eval phi) lsr)) (interp L (IndSpec_M3N L SS M N) (Level_substVal
    phi (IndSpec_recLparams SS) lsr) rho (IndSpec_rec1Type SS N))
Proof
  ni_intro >> ni_reader >>
  ni_use IndSpec_wd_rec1Type [ni_r,`rho`]
    (strip_assume_tac o SIMP_RULE bool_ss [ASSUME ``SetLib (L : 'V lib)``,
       IndSpec_rec1Type_eq,WellDenoted_mkPis]) >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  ni_use IndSpec_memberIdx_fits (ni_env @ [ni_r]) assume_tac >>
  ni_use IndSpec_rec1Set_eq (ni_env @ [`phi`,`rho`,`lsr`])
    (fn th => rewrite_tac [CONV_RULE (LAND_CONV (SIMP_CONV bool_ss [IndSpec_M3N_def])) th]) >>
  ASM_SIMP_TAC bool_ss [IndSpec_rec1Type_eq,interp_mkPis] >>
  ni_lam >>
  rpt conj_tac >>
  (rpt (gen_tac ORELSE disch_tac) >>
    ni_use IndSpec_fits_rec1Ctx_split [`SS`,`L`,ni_m,ni_r,`N`,`rho`,`vs`]
      (Q.X_CHOOSE_THEN `tt` (Q.X_CHOOSE_THEN `minsK`
       (Q.X_CHOOSE_THEN `mins` (Q.X_CHOOSE_THEN `m1` (Q.X_CHOOSE_THEN `mot`
       (Q.X_CHOOSE_THEN `ps` strip_assume_tac)))))) >>
    qpat_x_assum `(vs : 'V list) = _` SUBST_ALL_TAC >>
    ni_use IndSpec_Reader_fits_rec1Ctx_iff
      ([`SS`,`N`,`L`,`M`,ni_r,`env`,ni_m,ni_r,`rho`,`tt`,`minsK`,`mins`,`m1`,`mot`,`ps`])
      (fn th => FIRST_ASSUM (fn h => STRIP_ASSUME_TAC (EQ_MP th h))) >>
    `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) lsr)
      rho SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params] >>
    ni_use IndSpec_wd_extrasN_of_rec1Ctx [`SS`,`N`,ni_m,ni_r,`rho`,`ps`] assume_tac >>
    ni_use IndSpec_recs_typed (ni_env @ [ni_r,`rho`,`ps`,`m1`,`mot`,`mins`,`minsK`])
      strip_assume_tac >>
    ni_use IndSpec_read_rec1Body [`SS`,ni_m,ni_r,`N`,`tt`,`minsK`,`mins`,`m1`,`mot`,`ps`,`rho`] (fn th => rewrite_tac[th]))
  >- (ni_use IndSpec_rec1F_read [`SS`,`M`,`MAP (Level_substVal phi (IndSpec_recLparams SS) lsr) SS.toIndBase.lparams`,`N`,`tt`,`minsK`,`mins`,`m1`,`mot`,`ps`,`rho`] (fn th => rewrite_tac[th]) >>
      metis_tac[])
  >- (`L.Mem L.pt L.one` by fs[SetLib_def] >> metis_tac[])
  >- metis_tac[]
QED

(* Lean: Fragment.IndSpec.type_ok_recN  NestIota.lean:1458 *)
Theorem IndSpec_type_ok_recN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho ls. (LENGTH ls = LENGTH (IndSpec_recInfoN SS N).lparams) ==>
  (WellDenoted L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_recInfoN SS N).lparams ls
    (IndSpec_recInfoN SS N).type) /\ (SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL
    (IndSpec_recInfoN SS N).lparams ls (IndSpec_recInfoN SS N).type)) /\ L.Mem (IndSpec_M3N L SS M N
    SS.toIndBase.recName (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL
    (IndSpec_recInfoN SS N).lparams ls (IndSpec_recInfoN SS N).type))))
Proof
  simp[IndSpec_recInfoN_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  simp[WellDenoted_instL,interp_instL] >> rpt conj_tac
  >- metis_tac[IndSpec_wd_recTypeN]
  >- (rewrite_tac[IndSpec_recTypeN_eq] >> irule IsTy_interp_mkPis >>
      simp[IndSpec_recCtxN_def])
  >- (`SS.toIndBase.recName <> N.aux` by metis_tac[IndSpec_OkN_rec_ne_aux] >>
      `IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) ls) =
        IndSpec_recSetN L SS M N (MAP (Level_eval phi) ls)` by simp[IndSpec_M3N_def] >>
      asm_rewrite_tac[] >> metis_tac[IndSpec_recSetN_mem])
QED

(* Lean: Fragment.IndSpec.type_ok_rec1  NestIota.lean:1475 *)
Theorem IndSpec_type_ok_rec1:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho ls. (LENGTH ls = LENGTH (IndSpec_rec1Info SS N).lparams) ==>
  (WellDenoted L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams ls
    (IndSpec_rec1Info SS N).type) /\ (SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL
    (IndSpec_rec1Info SS N).lparams ls (IndSpec_rec1Info SS N).type)) /\ L.Mem (IndSpec_M3N L SS M N N.aux
    (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS
    N).lparams ls (IndSpec_rec1Info SS N).type))))
Proof
  simp[IndSpec_rec1Info_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  simp[WellDenoted_instL,interp_instL] >> rpt conj_tac
  >- metis_tac[IndSpec_wd_rec1Type]
  >- (rewrite_tac[IndSpec_rec1Type_eq] >> irule IsTy_interp_mkPis >>
      simp[IndSpec_rec1Ctx_def])
  >- (
      `IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) ls) =
        IndSpec_rec1Set L SS M N (MAP (Level_eval phi) ls)` by simp[IndSpec_M3N_def] >>
      asm_rewrite_tac[] >> metis_tac[IndSpec_rec1Set_mem])
QED

(* Lean: Fragment.IndSpec.fits_extrasN_iff'  NestIota.lean:1495 *)
Theorem IndSpec_fits_extrasN_iff':
  IndLib (L : 'V lib) ==>
  !env SS N M. BlockModel L env M ==>
  !phir rho ps minsK mins m1 m'. (LENGTH minsK = NestInfo_nK N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  (FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_extrasN SS N) ((minsK ++ mins) ++ [m1;
    m']) <=> (L.Mem m' (interp L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_motiveTy SS)) /\
    (L.Mem m1 (interp L (IndSpec_M3N L SS M N) phir (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\
    (FitsVals L (IndSpec_M3N L SS M N) phir (consList [m1; m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins
    /\ FitsVals L (IndSpec_M3N L SS M N) phir (consList (mins ++ [m1; m']) (consList ps rho))
    (IndSpec_minorsCtxK SS N) minsK))))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  rewrite_tac[IndSpec_extrasN_def,GSYM APPEND_ASSOC] >>
  ASM_SIMP_TAC bool_ss [FitsVals_append,IndSpec_length_minorsCtxN,
       IndSpec_length_minorsCtxK,FitsVals_def,consList_def,consList_append,CONJ_ASSOC]
QED

(* Lean: Fragment.IndSpec.rec_app_memN  NestIota.lean:1515 *)
Theorem IndSpec_rec_app_memN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !ps m1 m' mins minsK iss t. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps
    rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList [m1; m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
    FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;
    m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==> FitsVals L M (IndSpec_psi SS (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
    iss ==> L.Mem t (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) ps iss) ==> (FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) rho (IndSpec_recCtxN SS N) (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m']) ++
    ps) /\ (L.Mem (appList L (IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) us))
    (((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++ REVERSE iss) ++ [t])) (appList L m'
    (REVERSE iss ++ [t])) /\ (SpineOk L (IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) us))
    (((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++ REVERSE iss) ++ [t]) /\ (~(IndSpec_qv
    SS (Level_substVal phi (IndSpec_recLparams SS) us)) ==> (appList L (IndSpec_M3N L SS M N
    SS.toIndBase.recName (MAP (Level_eval phi) us)) (((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE
    minsK) ++ REVERSE iss) ++ [t]) = IndSpec_recSemN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
    us) SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> iss t)))))
Proof
  ni_intro >>
  rename1 `LENGTH lsr = LENGTH (IndSpec_recLparams SS)` >> ni_reader >>
  `LENGTH iss = IndSpec_nI SS` by metis_tac[FitsVals_length,IndSpec_nI_def] >>
  ni_use IndSpec_Reader_fits_recCtxN_iff
    [`SS`,`N`,`L`,`M`,ni_r,`env`,ni_m,ni_r,`rho`,`t`,`iss`,`minsK`,`mins`,`m1`,`m'`,`ps`]
    (fn th => SUBGOAL_THEN (lhs (concl th)) assume_tac >-
       (irule (snd (EQ_IMP_RULE th)) >> asm_rewrite_tac[])) >>
  `REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK ++ REVERSE iss ++ [t] =
    REVERSE ((t :: iss) ++ minsK ++ mins ++ [m1; m'] ++ ps)` by
       simp[REVERSE_APPEND,APPEND_ASSOC] >>
  `SS.toIndBase.recName <> N.aux` by metis_tac[IndSpec_OkN_rec_ne_aux] >>
  `IndSpec_recSetN L SS M N (MAP (Level_eval phi) lsr) =
   IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) lsr)` by
     simp[IndSpec_M3N_def] >>
  ni_use IndSpec_recSetN_mem (ni_env @ [`phi`,`rho`,`lsr`])
    (assume_tac o REWRITE_RULE
      [ASSUME ``IndSpec_recSetN (L : 'V lib) SS M N (MAP (Level_eval phi) lsr) =
          IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) lsr)``] o
      SIMP_RULE bool_ss [ASSUME ``SetLib (L : 'V lib)``,IndSpec_recTypeN_eq,interp_mkPis]) >>
  ni_use IndSpec_wd_recTypeN [ni_r,`rho`]
    (strip_assume_tac o SIMP_RULE bool_ss [ASSUME ``SetLib (L : 'V lib)``,
       IndSpec_recTypeN_eq,WellDenoted_mkPis]) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qpat_assum `_ = REVERSE _` (fn th => rewrite_tac [th]) >>
  conj_tac
  >- (qpat_assum `L.Mem _ (piCtx L _ _ _ _ _)` (fn h =>
        qpat_assum `FitsVals L _ _ rho (IndSpec_recCtxN SS N) _` (fn hfit =>
          mp_tac (MATCH_MP (MATCH_MP (MATCH_MP appList_mem_of_piCtx
                     (ASSUME ``SetLib (L : 'V lib)``)) h) hfit))) >>
      BETA_TAC >>
      ni_use IndSpec_read_recBodyN
        [`SS`,ni_m,ni_r,`N`,`t`,`iss`,`minsK`,`mins`,`m1`,`m'`,`ps`,`rho`]
        (fn th => rewrite_tac[th]) >>
      simp[]) >>
  conj_tac
  >- (qpat_assum `L.Mem _ (piCtx L _ _ _ _ _)` (fn h =>
        qpat_assum `FitsVals L _ _ rho (IndSpec_recCtxN SS N) _` (fn hfit =>
          match_mp_tac (MATCH_MP (MATCH_MP (MATCH_MP spineOk_of_piCtx
                     (ASSUME ``IndLib (L : 'V lib)``)) h) hfit))) >>
      metis_tac[CtxWD_ty]) >>
  disch_tac >>
  ni_use IndSpec_recSetN_eq (ni_env @ [`phi`,`rho`,`lsr`])
    (fn th => rewrite_tac[th]) >>
  ASM_SIMP_TAC bool_ss [appList_lamCtx] >>
  ni_use IndSpec_recFN_read
    [`SS`,`M`,`MAP (Level_substVal phi (IndSpec_recLparams SS) lsr) SS.toIndBase.lparams`,
     `N`,`t`,`iss`,`minsK`,`mins`,`m1`,`m'`,`ps`,`rho`]
    (fn th => rewrite_tac[th])
QED

end
