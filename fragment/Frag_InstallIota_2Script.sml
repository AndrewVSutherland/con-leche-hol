Theory Frag_InstallIota_2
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
  Frag_InstallIota_1

Theorem iota2_reader[local]:
  IndLib L /\ LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Ok lo SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phi
Proof
  rpt strip_tac >>
  imp_res_tac IndSpec_reader3 >> fs[IndSpec_Reader2_def]
QED

Theorem iota2_idx[local]:
  IndLib L /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==> MEM c SS.toIndBase.ctors ==>
  LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  CtxWD L (IndSpec_M3 L SS M) phi (consList ps rho) (IndSpec_fieldCtx SS c.fields) /\
  (!fs. IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
          (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs ==>
        FitsVals L (IndSpec_M3 L SS M) phi (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs)
Proof
  rpt (disch_then strip_assume_tac) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phi`
    by metis_tac[iota2_reader] >>
  `WellDenoted L (IndSpec_M3 L SS M) phi rho (IndSpec_ctorType SS c)`
    by metis_tac[IndSpec_wd_ctorType] >>
  `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi rho (IndSpec_ctorType SS c))`
    by metis_tac[IndSpec_ty_ctorType] >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of_plain] >>
  drule_all IndSpec_Reader_idxFit_of_wd >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.fits_ruleCtx  InstallIota.lean:307 *)
Theorem IndSpec_fits_ruleCtx:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phir rho c. MEM c SS.toIndBase.ctors ==>
    !fs mins m' ps. LENGTH fs = LENGTH c.fields ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==>
    (FitsVals L (IndSpec_M3 L SS M) phir rho (IndSpec_ruleCtx SS c) (fs ++ mins ++ [m'] ++ ps) <=>
      FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
      L.Mem m' (interp L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_motiveTy SS)) /\
      FitsVals L (IndSpec_M3 L SS M) phir (cons m' (consList ps rho)) (IndSpec_minorsCtx SS) mins /\
      IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `IndSpec_Reader L SS env M phir (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phir`
    by metis_tac[iota2_reader] >>
  `IndSpec_NestFit L SS M phir` by metis_tac[IndSpec_NestFit_of_plain] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f`
    by metis_tac[IndSpec_Scoped_def] >>
  `FitsVals L (IndSpec_M3 L SS M) phir rho SS.toIndBase.params ps <=>
   FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps`
    by metis_tac[IndSpec_Reader_fits_params] >>
  pure_rewrite_tac [IndSpec_ruleCtx_def, GSYM APPEND_ASSOC] >>
  simp[Once FitsVals_append, IndSpec_length_fieldCtxAt] >>
  simp[Once FitsVals_append, IndSpec_length_minorsCtx] >>
  simp[Once FitsVals_append, IndSpec_length_minorsCtx] >>
  simp[FitsVals_def, consList_def] >>
  simp[Once consList_append] >>
  simp[IndSpec_fieldCtxAt_def, Once FitsVals_liftCtx_liftN] >>
  eq_tac >> strip_tac >>
  `CtxWD L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields)`
    by (metis_tac[iota2_idx]) >>
  drule_all IndSpec_Reader_fits_fieldCtx >>
  disch_then (qspec_then `fs` mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.wd_fieldDom  InstallIota.lean:341 *)
Theorem IndSpec_wd_fieldDom:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phir rho c. MEM c SS.toIndBase.ctors ==>
    !ps fs. LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs ==>
    !k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
    WellDenoted L (IndSpec_M3 L SS M) phir (consList (IndSpec_earlier fs k) (consList ps rho))
      (IndSpec_fieldDom SS k f)
Proof
  rpt strip_tac >>
  `CtxWD L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields) /\
   FitsVals L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs`
    by (metis_tac[iota2_idx]) >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - k) = k /\
   LENGTH c.fields - 1 - k + 1 = LENGTH c.fields - k`
    by decide_tac >>
  `oEL (LENGTH c.fields - 1 - k) (IndSpec_fieldCtx SS c.fields) = SOME (IndSpec_fieldDom SS k f)`
    by simp[IndSpec_fieldCtx_getElemQ] >>
  `FitsVals L (IndSpec_M3 L SS M) phir (consList ps rho)
    (DROP (LENGTH c.fields - 1 - k + 1) (IndSpec_fieldCtx SS c.fields))
    (DROP (LENGTH c.fields - 1 - k + 1) fs)`
    by metis_tac[IndSpec_FitsVals_drop] >>
  drule_all IndSpec_CtxWD_getElemQ >> simp[IndSpec_earlier_def]
QED
