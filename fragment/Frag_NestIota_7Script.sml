Theory Frag_NestIota_7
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
  Frag_NestIota_6

(* Lean: Fragment.IndSpec.K_ctors_stored  NestIota.lean:1163 *)
Theorem IndSpec_K_ctors_stored:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==> !j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env c.name)
Proof
  rpt strip_tac >>
  `!k d. oEL k N.K.ctors = SOME d ==>
      Env_findQ env d.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) d)` by
    metis_tac[IndSpec_K_law] >>
  res_tac >> simp[]
QED

(* Lean: Fragment.IndSpec.memberIdx_fits  NestIota.lean:1167 *)
Theorem IndSpec_memberIdx_fits:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
    (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)
Proof
  rpt strip_tac >> metis_tac[IndSpec_class_reading]
QED

(* Lean: Fragment.IndSpec.wdFieldCtxN  NestIota.lean:1177 *)
Theorem IndSpec_wdFieldCtxN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho c. MEM c SS.toIndBase.ctors ==>
  !ps. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> CtxWD L (IndSpec_M3N L SS M N) phi (consList ps rho) (IndSpec_fieldCtx SS
    c.fields)
Proof
  rpt strip_tac >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi` by
    metis_tac[IndSpec_reader3N, IndSpec_Reader2_def] >>
  `WellDenoted L (IndSpec_M3N L SS M N) phi rho (IndSpec_ctorType SS c)` by
    metis_tac[IndSpec_wd_ctorTypeN] >>
  `SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) phi rho (IndSpec_ctorType SS c))` by
    metis_tac[IndSpec_ty_ctorTypeN] >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_nestFit] >>
  metis_tac[IndSpec_Reader_idxFit_of_wd]
QED

(* Lean: Fragment.IndSpec.recSetN_eq  NestIota.lean:1186 *)
Theorem IndSpec_recSetN_eq:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  (IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) us) = lamCtx L (IndSpec_M3N L SS M N)
    (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recCtxN SS N) (\rho'. if IndSpec_qv SS
    (Level_substVal phi (IndSpec_recLparams SS) us) then L.pt else IndSpec_recSemN L SS M (MAP (Level_substVal
    phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N (readEnv (IndSpec_nP SS) (shiftE ((1 + IndSpec_nI
    SS) + IndSpec_oN SS N) 0 rho')) <| m := rho' (IndSpec_nI SS + IndSpec_oN SS N); m1 := rho' ((IndSpec_nI SS
    + IndSpec_oN SS N) - 1); mins := readEnv (IndSpec_n SS) (shiftE ((1 + IndSpec_nI SS) + NestInfo_nK N) 0
    rho'); minsK := readEnv (NestInfo_nK N) (shiftE (1 + IndSpec_nI SS) 0 rho') |> (readEnv (IndSpec_nI SS)
    (shiftE 1 0 rho')) (rho' 0)))
Proof
  rpt strip_tac >>
  qabbrev_tac `v1 = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) us)` >>
  qabbrev_tac `v2 = Level_substVal phi (IndSpec_recLparams SS) us` >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_Scoped (NestInfo_KS N) env` by metis_tac[IndSpec_K_law] >>
  `!j c. oEL j N.K.ctors = SOME c ==> IS_SOME (Env_findQ env c.name)` by
    metis_tac[IndSpec_K_ctors_stored] >>
  `IndSpec_RecAgree v1 v2 SS` by simp[Abbr`v1`, Abbr`v2`, IndSpec_recAgree_of] >>
  `!n. MEM n SS.toIndBase.lparams ==> v1 n = v2 n` by
    simp[Abbr`v1`, Abbr`v2`, IndSpec_recVal_agree, IndSpec_lparams_sub_recLparams] >>
  `MAP v1 SS.toIndBase.lparams = MAP v2 SS.toIndBase.lparams` by
    simp[Abbr`v1`, Abbr`v2`, IndSpec_block_levels_eq] >>
  `IndSpec_qv SS v1 = IndSpec_qv SS v2` by metis_tac[IndSpec_RecAgree_q_holds] >>
  `IndSpec_Reader2 L env SS M v2 (IndSpec_M2 L SS M) v1` by
    metis_tac[IndSpec_reader2N] >>
  `IndSpec_Reader2 L env SS M v2 (IndSpec_M3N L SS M N) v2` by
    metis_tac[IndSpec_reader3N] >>
  `CtxWD L (IndSpec_M3N L SS M N) v2 rho (IndSpec_recCtxN SS N)` by
    (`WellDenoted L (IndSpec_M3N L SS M N) v2 rho (IndSpec_recTypeN SS N)` by
      metis_tac[IndSpec_wd_recTypeN] >>
     qpat_assum `SetLib L` (fn hL =>
       qpat_assum `WellDenoted L _ _ _ _` (fn hw =>
         ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE [IndSpec_recTypeN_eq, MATCH_MP WellDenoted_mkPis hL] hw))))) >>
  `!ps. FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
      FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
        (IndSpec_memberIdx L SS M (MAP v2 SS.toIndBase.lparams) N ps)` by
    metis_tac[IndSpec_memberIdx_fits] >>
  `!c. MEM c SS.toIndBase.ctors ==> !ps. LENGTH ps = IndSpec_nP SS ==>
      FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
      CtxWD L (IndSpec_M3N L SS M N) v2 (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    metis_tac[IndSpec_wdFieldCtxN] >>
  `CtxAgree L (IndSpec_M2 L SS M) (IndSpec_M3N L SS M N) v1 v2 (base L) rho
     (IndSpec_recCtxN SS N)` by
    metis_tac[IndSpec_Reader2_agree_recCtxN] >>
  `SS.toIndBase.recName <> N.aux` by metis_tac[IndSpec_OkN_rec_ne_aux] >>
  `IndSpec_M3N L SS M N SS.toIndBase.recName (MAP (Level_eval phi) us) =
     IndSpec_recSetN L SS M N (MAP (Level_eval phi) us)` by simp[IndSpec_M3N_def] >>
  qpat_assum `Abbrev (v1 = _)` (fn th => simp[IndSpec_recSetN_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule lamCtx_congr2 >> simp[] >> rpt strip_tac >>
  drule_all IndSpec_fits_recCtxN_split >> strip_tac >>
  gvs[APPEND_ASSOC] >>
  qpat_assum `IndLib L` (fn th =>
    mp_tac (Q.SPECL [`SS`, `M`, `MAP v2 SS.toIndBase.lparams`, `N`, `tt`, `iss`, `minsK`, `mins`, `m1`, `m`, `ps`]
      (MATCH_MP IndSpec_recFN_read th))) >>
  simp[APPEND_ASSOC] >>
  disch_then (fn th => simp[Q.SPEC `base L` th, Q.SPEC `rho` th])
QED

(* Lean: Fragment.IndSpec.rec1Set_eq  NestIota.lean:1228 *)
Theorem IndSpec_rec1Set_eq:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us) = lamCtx L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) rho (IndSpec_rec1Ctx SS N) (\rho'. if IndSpec_qv SS (Level_substVal phi
    (IndSpec_recLparams SS) us) then L.pt else IndSpec_rec1Sem L SS M (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_oN SS N)
    0 rho')) <| m := rho' (IndSpec_oN SS N); m1 := rho' (IndSpec_oN SS N - 1); mins := readEnv (IndSpec_n SS)
    (shiftE (1 + NestInfo_nK N) 0 rho'); minsK := readEnv (NestInfo_nK N) (shiftE 1 0 rho') |> (rho' 0)))
Proof
  rpt strip_tac >>
  qabbrev_tac `v1 = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) us)` >>
  qabbrev_tac `v2 = Level_substVal phi (IndSpec_recLparams SS) us` >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_Scoped (NestInfo_KS N) env` by metis_tac[IndSpec_K_law] >>
  `!j c. oEL j N.K.ctors = SOME c ==> IS_SOME (Env_findQ env c.name)` by
    metis_tac[IndSpec_K_ctors_stored] >>
  `IndSpec_RecAgree v1 v2 SS` by simp[Abbr`v1`, Abbr`v2`, IndSpec_recAgree_of] >>
  `!n. MEM n SS.toIndBase.lparams ==> v1 n = v2 n` by
    simp[Abbr`v1`, Abbr`v2`, IndSpec_recVal_agree, IndSpec_lparams_sub_recLparams] >>
  `MAP v1 SS.toIndBase.lparams = MAP v2 SS.toIndBase.lparams` by
    simp[Abbr`v1`, Abbr`v2`, IndSpec_block_levels_eq] >>
  `IndSpec_qv SS v1 = IndSpec_qv SS v2` by metis_tac[IndSpec_RecAgree_q_holds] >>
  `IndSpec_Reader2 L env SS M v2 (IndSpec_M2 L SS M) v1` by
    metis_tac[IndSpec_reader2N] >>
  `IndSpec_Reader2 L env SS M v2 (IndSpec_M3N L SS M N) v2` by
    metis_tac[IndSpec_reader3N] >>
  `CtxWD L (IndSpec_M3N L SS M N) v2 rho (IndSpec_rec1Ctx SS N)` by
    (`WellDenoted L (IndSpec_M3N L SS M N) v2 rho (IndSpec_rec1Type SS N)` by
      metis_tac[IndSpec_wd_rec1Type] >>
     qpat_assum `SetLib L` (fn hL =>
       qpat_assum `WellDenoted L _ _ _ _` (fn hw =>
         ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE [IndSpec_rec1Type_eq, MATCH_MP WellDenoted_mkPis hL] hw))))) >>
  `!ps. FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
      FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
        (IndSpec_memberIdx L SS M (MAP v2 SS.toIndBase.lparams) N ps)` by
    metis_tac[IndSpec_memberIdx_fits] >>
  `!c. MEM c SS.toIndBase.ctors ==> !ps. LENGTH ps = IndSpec_nP SS ==>
      FitsVals L M (IndSpec_psi SS (MAP v2 SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
      CtxWD L (IndSpec_M3N L SS M N) v2 (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    metis_tac[IndSpec_wdFieldCtxN] >>
  `CtxAgree L (IndSpec_M2 L SS M) (IndSpec_M3N L SS M N) v1 v2 (base L) rho
     (IndSpec_rec1Ctx SS N)` by
    metis_tac[IndSpec_Reader2_agree_rec1Ctx] >>
  
  `IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us) =
     IndSpec_rec1Set L SS M N (MAP (Level_eval phi) us)` by simp[IndSpec_M3N_def] >>
  qpat_assum `Abbrev (v1 = _)` (fn th => simp[IndSpec_rec1Set_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule lamCtx_congr2 >> simp[] >> rpt strip_tac >>
  drule_all IndSpec_fits_rec1Ctx_split >> strip_tac >>
  gvs[APPEND_ASSOC] >>
  qpat_assum `IndLib L` (fn th =>
    mp_tac (Q.SPECL [`SS`, `M`, `MAP v2 SS.toIndBase.lparams`, `N`, `tt`, `minsK`, `mins`, `m1`, `m`, `ps`]
      (MATCH_MP IndSpec_rec1F_read th))) >>
  simp[APPEND_ASSOC] >>
  disch_then (fn th => simp[Q.SPEC `base L` th, Q.SPEC `rho` th])
QED
