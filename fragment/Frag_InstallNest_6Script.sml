Theory Frag_InstallNest_6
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
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2 Frag_InstallNest_3 Frag_InstallNest_4
  Frag_InstallNest_5
Libs intLib

Theorem installNest6_univ_mono:
  IndLib L ==> m <= n ==> L.Mem A (L.univv m) ==> L.Mem A (L.univv n)
Proof
  rw[IndLib_def, UnivLib_def, SetLib_def] >> metis_tac[]
QED

Theorem installNest6_bound:
  LevelOracle lo ==> ~IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==>
  IndSpec_u0 SS (MAP phi SS.toIndBase.lparams) = Level_eval phi SS.toIndBase.sort ==>
  IndSpec_FieldBound lo SS v ==> Level_eval phi v <= IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)
Proof
  rpt strip_tac >>
  `IndSpec_u0 SS (MAP phi SS.toIndBase.lparams) <> 0` by metis_tac[IndSpec_u0_ne_zero] >>
  fs[LevelOracle_def, IndSpec_FieldBound_def] >>
  metis_tac[Level_eval_def]
QED

Theorem installNest6_transfer:
  (?lo env MX FF Gamma s v rho k. IndLib L /\ LevelOracle lo /\ EnvModel L (IndSpec_envInd SS env) MX /\
  IndSpec_Reader L SS env M phi FF MX phi /\
  Expr_Scoped env SS.toIndBase.lparams k AA /\ k <= LENGTH vs + LENGTH ps /\
  Infer lo (IndSpec_envInd SS env) Gamma AA s /\
  Red lo (IndSpec_envInd SS env) Gamma s (Expr_sort v) /\
  Sat L MX phi Gamma (consList (vs ++ ps) rho) /\
  Level_eval phi v <= IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)) ==>
  L.Mem (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
    (consList vs (envP L ps)) AA) (L.univv (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))
Proof
  rpt strip_tac >>
  `IndLib L /\ LevelOracle lo` by simp[] >>
  `L.Mem (interp L MX phi (consList (vs ++ ps) rho) AA) (L.univv (Level_eval phi v))` by
    (drule_all IndSpec_univ_of_sortN_of >> simp[]) >>
  `interp L MX phi (consList (vs ++ ps) rho) AA =
   interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList vs (envP L ps)) AA` by
    (simp[consList_append] >> irule IndSpec_Reader_read >> metis_tac[]) >>
  metis_tac[installNest6_univ_mono]
QED

(* Lean: Fragment.IndSpec.domsBounded_ofN  InstallNest.lean:663 *)
Theorem IndSpec_domsBounded_ofN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi (rho : num -> 'V) ps. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps
Proof
  strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `IndSpec_NoRecDep SS` by fs[IndSpec_Scoped_def, IndSpec_NoRecDep_def] >>
  `IndSpec_ContOk L SS M (MAP phi SS.toIndBase.lparams) ps` by
    (irule IndSpec_contOk >> simp[] >> metis_tac[]) >>
  irule (Q.INST [‘ls’ |-> ‘MAP phi SS.toIndBase.lparams’,
                 ‘Y’ |-> ‘IndSpec_oneSet L SS (MAP phi SS.toIndBase.lparams)’,
                 ‘y’ |-> ‘IndSpec_oneVal L SS (MAP phi SS.toIndBase.lparams)’]
            IndSpec_domsBounded_of_fam) >>
  asm_simp_tac bool_ss [IndSpec_oneSet_mem_univ, IndSpec_oneVal_mem_adm] >>
  rpt strip_tac >>
  `(IndLib L /\ LevelOracle lo)` by simp[] >>
  qabbrev_tac `FF = (\ls (ws : 'V list) (iss : 'V list). IndSpec_oneSet L SS ls)` >>
  qabbrev_tac `MX = IndSpec_M1F L SS M FF` >>
  `!ls ws iss. L.Mem (FF ls ws iss) (SetLib_typeU L (IndSpec_u0 SS ls))` by
    simp[Abbr`FF`, IndSpec_oneFamF_typeU] >>
  `!ls ws iss. IndSpec_adm L SS ls (FF ls ws iss) = FF ls ws iss` by
    simp[Abbr`FF`, IndSpec_oneFamF_adm] >>
  `EnvModel L (IndSpec_envInd SS env) MX` by
    (simp[Abbr`MX`] >> irule IndSpec_mIndFN >> metis_tac[]) >>
  `IndSpec_Reader L SS env M phi FF MX phi` by
    (simp[Abbr`MX`] >> irule IndSpec_readerFN >> metis_tac[]) >>
  `IndSpec_NestFit L SS M phi` by
    (irule IndSpec_nestFit >> simp[] >> metis_tac[]) >>
  `WellDenoted L MX phi rho (IndSpec_ctorType SS c)` by
    (irule IndSpec_wd_ctorTypeN_of >> simp[] >> qexistsl_tac [`N`, `env`, `lo`] >> simp[]) >>
  `CtxWD L MX phi rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
    (qpat_x_assum `WellDenoted L MX phi rho (IndSpec_ctorType SS c)` mp_tac >>
     simp[IndSpec_ctorType_def, WellDenoted_mkPis]) >>
  drule_all_then strip_assume_tac IndSpec_CtxWD_append' >>
  `FitsVals L MX phi rho SS.toIndBase.params ps` by
    (drule_all (Q.INST [`ps` |-> `ps`, `rho` |-> `rho`] IndSpec_Reader_fits_params) >> simp[]) >>
  `CtxWD L MX phi (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by metis_tac[] >>
  `!i f'. oEL i c.fields = SOME f' ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f'` by
    fs[IndSpec_Scoped_def] >>
  `!i f'. oEL i (DROP (LENGTH c.fields - k) c.fields) = SOME f' ==>
     IndSpec_fieldScoped SS env (LENGTH (DROP (LENGTH c.fields - k) c.fields) - 1 - i) f'` by
    (asm_simp_tac bool_ss [oEL_DROP, LENGTH_DROP] >> rpt strip_tac >>
     `LENGTH c.fields - (LENGTH c.fields - k) - 1 - i =
       LENGTH c.fields - 1 - (LENGTH c.fields - k + i)` by
       (POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     asm_rewrite_tac[] >> first_x_assum irule >> asm_rewrite_tac[]) >>
  `CtxWD L MX phi (consList ps rho) (IndSpec_fieldCtx SS (DROP (LENGTH c.fields - k) c.fields))` by
    (simp[GSYM IndSpec_fieldCtx_drop] >> irule CtxWD_drop >> simp[]) >>
  `FF (MAP phi SS.toIndBase.lparams) ps =
    IndSpec_constFam (IndSpec_oneSet L SS (MAP phi SS.toIndBase.lparams))` by
    simp[Abbr`FF`, FUN_EQ_THM, IndSpec_constFam_def] >>
  `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps
     (DROP (LENGTH c.fields - k) c.fields) fs` by
    asm_rewrite_tac[] >>
  `FitsVals L MX phi (consList ps rho) (IndSpec_fieldCtx SS (DROP (LENGTH c.fields - k) c.fields)) fs` by
    (qpat_x_assum `IndSpec_FitsFields L SS M _ (FF _ _) ps _ fs` mp_tac >>
     drule_all (Q.INST [`vs` |-> `fs`, `fields` |-> `DROP (LENGTH c.fields - k) c.fields`]
       IndSpec_Reader_fits_fieldCtx) >> metis_tac[]) >>
  `LENGTH fs = k` by
    (drule_all IndSpec_FitsFields_length >> simp[LENGTH_DROP] >> intLib.ARITH_TAC) >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - k) = k` by intLib.ARITH_TAC >>
  `LENGTH c.fields - 1 - k + 1 = LENGTH c.fields - k` by intLib.ARITH_TAC >>
  `oEL (LENGTH c.fields - 1 - k) (IndSpec_fieldCtx SS c.fields) = SOME (IndSpec_fieldDom SS k f)` by
    simp[IndSpec_fieldCtx_getElemQ] >>
  `IndSpec_fieldScoped SS env k f` by metis_tac[] >>
  qabbrev_tac `i = LENGTH c.fields - 1 - k` >>
  qabbrev_tac `D = DROP (i + 1) (IndSpec_fieldCtx SS c.fields)` >>
  `FitsVals L MX phi (consList ps rho) D fs` by simp[Abbr`D`, Abbr`i`, IndSpec_fieldCtx_drop] >>
  `LENGTH D = LENGTH fs` by
    (simp[Abbr`D`, Abbr`i`, LENGTH_DROP, IndSpec_length_fieldCtx] >> intLib.ARITH_TAC) >>
  `!ws. FitsVals L MX phi rho SS.toIndBase.params ws ==> CtxWD L MX phi (consList ws rho) D` by
    (simp[Abbr`D`] >> rpt strip_tac >> irule CtxWD_drop >> simp[] >> metis_tac[]) >>
  `Level_paramsIn SS.toIndBase.lparams SS.toIndBase.sort` by fs[IndSpec_Scoped_def] >>
  `IndSpec_u0 SS (MAP phi SS.toIndBase.lparams) = Level_eval phi SS.toIndBase.sort` by
    (drule_all_then ACCEPT_TAC IndSpec_Reader_u0_eq) >>
  `!v. IndSpec_FieldBound lo SS v ==> Level_eval phi v <= IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)` by
    (gen_tac >> strip_tac >> irule installNest6_bound >> simp[] >>
     qexists_tac `lo` >> simp[]) >>
  qpat_x_assum `IndSpec_u0 SS _ = Level_eval phi _` (K ALL_TAC) >>
  (Cases_on `f` >> fs[IndSpec_fieldScoped_def, IndSpec_fieldDom_def]
  >- (
    rename1 `oEL i (IndSpec_fieldCtx SS c.fields) = SOME AA` >>
    `?s v. Infer lo (IndSpec_envInd SS env) (D ++ SS.toIndBase.params) AA s /\
           Red lo (IndSpec_envInd SS env) (D ++ SS.toIndBase.params) s (Expr_sort v) /\
           IndSpec_FieldBound lo SS v` by
      (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
       simp[IndSpec_OkN_def, Abbr`D`] >> metis_tac[]) >>
    `CtxWD L MX phi rho (D ++ SS.toIndBase.params)` by
      (irule IndSpec_CtxWD_append_of >> simp[]) >>
    `FitsVals L MX phi rho (D ++ SS.toIndBase.params) (fs ++ ps)` by
      simp[FitsVals_append] >>
    `Sat L MX phi (D ++ SS.toIndBase.params) (consList (fs ++ ps) rho)` by
      (irule Sat_of_fits >> simp[]) >>
    irule installNest6_transfer >>
    qexistsl_tac [`lo`, `env`, `MX`, `FF`, `D ++ SS.toIndBase.params`,
                  `s`, `v`, `rho`, `IndSpec_nP SS + k`] >>
    simp[] >> metis_tac[])
  >- (
    rename1 `oEL i c.fields = SOME (Field_reflexive tele es)` >>
    rpt strip_tac >>
    rename1 `oEL t tele = SOME TT` >>
    rename1 `FitsVals L M _ _ (DROP (t + 1) tele) ys` >>
    `!ws ws'. FitsVals L MX phi rho SS.toIndBase.params ws ==>
       FitsVals L MX phi (consList ws rho) D ws' ==>
       CtxWD L MX phi (consList ws' (consList ws rho)) tele` by
      (rpt strip_tac >>
       `WellDenoted L MX phi (consList ws' (consList ws rho))
          (Expr_mkPis tele (IndSpec_famAt SS (k + LENGTH tele) es))` by
         (irule (Q.INST [`i` |-> `i`, `Gamma` |-> `IndSpec_fieldCtx SS c.fields`] IndSpec_CtxWD_getElemQ) >>
          simp[Abbr`D`] >> metis_tac[]) >>
       qpat_x_assum `WellDenoted L MX phi _ (Expr_mkPis tele _)` mp_tac >>
       simp[WellDenoted_mkPis]) >>
    `CtxAgree L MX M phi (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
       (consList fs (consList ps rho)) (consList fs (envP L ps)) tele` by
      (irule (Q.INST [`k` |-> `k`, `env` |-> `env`, `FF` |-> `FF`] IndSpec_Reader_agree_tele) >> simp[] >> qexistsl_tac [`FF`, `env`] >> simp[]) >>
    `CtxAgree L MX M phi (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
       (consList fs (consList ps rho)) (consList fs (envP L ps)) (DROP (t + 1) tele)` by
      (irule IndSpec_CtxAgree_drop >> simp[]) >>
    qabbrev_tac `DD = DROP (t + 1) tele` >>
    `FitsVals L MX phi (consList fs (consList ps rho)) DD ys` by
      (drule_all (Q.INST [`vs` |-> `ys`, `Gamma` |-> `DD`] FitsVals_congr2) >> simp[]) >>
    `LENGTH ys = LENGTH DD` by metis_tac[FitsVals_length] >>
    `?s v. Infer lo (IndSpec_envInd SS env) (DD ++ D ++ SS.toIndBase.params) TT s /\
           Red lo (IndSpec_envInd SS env) (DD ++ D ++ SS.toIndBase.params) s (Expr_sort v) /\
           IndSpec_FieldBound lo SS v` by
      (qpat_x_assum `IndSpec_OkN lo SS N env` mp_tac >>
       simp[IndSpec_OkN_def, Abbr`D`, Abbr`DD`] >> metis_tac[]) >>
    `CtxWD L MX phi rho ((DD ++ D) ++ SS.toIndBase.params)` by
      (irule IndSpec_CtxWD_append_of >> simp[] >> rpt strip_tac >>
       irule IndSpec_CtxWD_append_of >> simp[] >> rpt strip_tac >>
       simp[Abbr`DD`] >> irule CtxWD_drop >> simp[] >> metis_tac[]) >>
    `FitsVals L MX phi rho ((DD ++ D) ++ SS.toIndBase.params) ((ys ++ fs) ++ ps)` by
      simp[FitsVals_append, GSYM APPEND_ASSOC] >>
    `Sat L MX phi (DD ++ D ++ SS.toIndBase.params) (consList ((ys ++ fs) ++ ps) rho)` by
      (simp[APPEND_ASSOC] >> irule Sat_of_fits >> simp[APPEND_ASSOC]) >>
    simp[GSYM consList_append] >>
    irule installNest6_transfer >>
    qexistsl_tac [`lo`, `env`, `MX`, `FF`, `DD ++ D ++ SS.toIndBase.params`,
                  `s`, `v`, `rho`, `IndSpec_nP SS + k + (LENGTH tele - 1 - t)`] >>
    simp[Abbr`DD`, LENGTH_DROP, ADD_ASSOC]))
QED
