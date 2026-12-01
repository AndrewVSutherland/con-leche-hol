Theory Frag_InstallNest_4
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
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2 Frag_InstallNest_3

(* Lean: Fragment.IndSpec.class_reading  InstallNest.lean:524 *)
Theorem IndSpec_class_reading:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  (?G. FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M (MAP phi SS.toIndBase.lparams) N ps G)) /\
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)
Proof
  strip_tac >> strip_tac >> strip_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `IndSpec_NestScoped SS env` by metis_tac[IndSpec_OkN_nestScoped] >>
  qpat_x_assum `IndSpec_NestScoped SS env` (mp_tac o REWRITE_RULE [IndSpec_NestScoped_def]) >>
  disch_then (qspec_then `N` mp_tac) >> simp[] >> strip_tac >>
  `N.p < NestInfo_nPK N` by fs[NestInfo_Positive_def] >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length,IndSpec_nP_def] >>
  qabbrev_tac `FF = \(ls:num list) (xs:'V list) (ys:'V list). IndSpec_oneSet L SS ls` >>
  `!ls xs ys. L.Mem (FF ls xs ys) (SetLib_typeU L (IndSpec_u0 SS ls))` by
    simp[Abbr`FF`,IndSpec_oneFamF_typeU] >>
  `!ls xs ys. IndSpec_adm L SS ls (FF ls xs ys) = FF ls xs ys` by
    simp[Abbr`FF`,IndSpec_oneFamF_adm] >>
  qabbrev_tac `MM = IndSpec_M1F L SS M FF` >>
  `IndSpec_Reader L SS env M phi FF MM phi` by
    (qunabbrev_tac `MM` >> irule IndSpec_readerFN >> metis_tac[]) >>
  `EnvModel L (IndSpec_envInd SS env) MM` by
    (qunabbrev_tac `MM` >> irule IndSpec_mIndFN >> metis_tac[]) >>
  `AgreeOn env M MM` by
    (qunabbrev_tac `MM` >> irule IndSpec_agree_M1FN >> metis_tac[]) >>
  `CtxWD L MM phi (base L) SS.toIndBase.params` by
    (`WellDenoted L MM phi (base L)
       (Expr_instL (IndSpec_indInfo SS).lparams (IndSpec_lvls SS) (IndSpec_indInfo SS).type)` by
       (qunabbrev_tac `MM` >>
        `LENGTH (IndSpec_lvls SS) = LENGTH (IndSpec_indInfo SS).lparams` by
          simp[IndSpec_lvls_def,IndSpec_indInfo_def] >>
        let
          fun use_asm q f = qpat_assum q f
        in
          use_asm `IndLib L` (fn il =>
          use_asm `LevelOracle lo` (fn ol =>
          use_asm `Env_Scoped env` (fn sc =>
          use_asm `BlockModel L env M` (fn bm =>
          use_asm `IndSpec_OkN lo SS N env` (fn ok =>
          use_asm `!ls xs ys. L.Mem (FF ls xs ys) _` (fn ty =>
          use_asm `!ls xs ys. IndSpec_adm L SS ls (FF ls xs ys) = FF ls xs ys` (fn ad =>
            let
              val th = foldl (fn (a,r) => MATCH_MP r a) IndSpec_type_ok_indFN
                [CONJ il ol,sc,bm,ok]
              val th = foldl (fn (a,r) => MATCH_MP r a) (Q.SPEC `FF` th) [ty,ad]
            in
              qspecl_then [`phi`,`base L`,`IndSpec_lvls SS`] mp_tac th >> simp[]
            end)))))))
        end) >>
     qpat_x_assum `WellDenoted L MM phi _ _` mp_tac >>
     simp[IndSpec_indInfo_def,IndSpec_lvls_def,WellDenoted_instL,Level_substVal_self,
       IndSpec_indType_def,WellDenoted_mkPis] >> metis_tac[IndSpec_CtxWD_append']) >>
  `FitsVals L MM phi (base L) SS.toIndBase.params ps` by
    metis_tac[IndSpec_Reader_fits_params] >>
  `Sat L MM phi SS.toIndBase.params (consList ps (base L))` by
    metis_tac[Sat_of_fits] >>
  `?TT u. Infer lo (IndSpec_envInd SS env) SS.toIndBase.params (IndSpec_classTy SS N 0) TT /\
         Red lo (IndSpec_envInd SS env) SS.toIndBase.params TT (Expr_sort u)` by
    (qpat_assum `IndSpec_OkN lo SS N env` (fn th =>
       FIRST (map ACCEPT_TAC (CONJUNCTS (REWRITE_RULE [IndSpec_OkN_def] th))))) >>
  `InferSem L (IndSpec_envInd SS env) MM phi SS.toIndBase.params (IndSpec_classTy SS N 0) TT` by
    metis_tac[infer_sound] >>
  `RedSem L (IndSpec_envInd SS env) MM phi SS.toIndBase.params TT (Expr_sort u)` by
    metis_tac[red_sound] >>
  `WellDenoted L MM phi (consList ps (base L)) (IndSpec_classTy SS N 0) /\
   L.Mem (interp L MM phi (consList ps (base L)) (IndSpec_classTy SS N 0))
     (SetLib_typeU L (Level_eval phi u))` by metis_tac[Infer_mem_typeU_of] >>
  `interp L MM phi (consList ps (base L)) (IndSpec_classTy SS N 0) <> L.pt` by
    metis_tac[SetLib_IsTy_of_mem_typeU,SetLib_IsTy_ne_pt] >>
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  qabbrev_tac `ks = IndSpec_lsK SS ls N` >>
  qabbrev_tac `KP = (NestInfo_KS N).toIndBase.params` >>
  `ks = MAP (Level_eval phi) N.lsK` by
    (qunabbrev_tac `ks` >> qunabbrev_tac `ls` >> metis_tac[IndSpec_lsK_eq_map]) >>
  `!ss. M N.K.name ss = IndSpec_famSet L (NestInfo_KS N) M ss` by
    metis_tac[IndSpec_K_law] >>
  `IndSpec_famSet L (NestInfo_KS N) M ks =
    lamCtx L MM phi (base L) (MAP (Expr_instL N.K.lparams N.lsK) KP)
      (\r. IndSpec_Fam L (NestInfo_KS N) M ks (readEnv (IndSpec_nP (NestInfo_KS N)) r) [])` by
    (qunabbrev_tac `KP` >> qunabbrev_tac `ks` >> qunabbrev_tac `ls` >>
     irule IndSpec_famSetK_eq >> metis_tac[]) >>
  `interp L MM phi (consList ps (base L)) (Expr_const N.K.name N.lsK) =
    lamCtx L MM phi (base L) (MAP (Expr_instL N.K.lparams N.lsK) KP)
      (\r. IndSpec_Fam L (NestInfo_KS N) M ks (readEnv (IndSpec_nP (NestInfo_KS N)) r) [])` by
    (simp[interp_const] >> metis_tac[AgreeOn_def]) >>
  `LENGTH (IndSpec_classArgs SS N 0) = LENGTH (MAP (Expr_instL N.K.lparams N.lsK) KP)` by
    (simp[Abbr`KP`,NestInfo_KS_def,IndBase_spec_def,GSYM NestInfo_nPK_def] >>
     metis_tac[IndSpec_length_classArgs]) >>
  qabbrev_tac `vs = REVERSE (MAP (interp L MM phi (consList ps (base L))) (IndSpec_classArgs SS N 0))` >>
  `FitsVals L MM phi (base L) (MAP (Expr_instL N.K.lparams N.lsK) KP) vs` by
    (qsuff_tac `FitsVals L MM phi (base L) (MAP (Expr_instL N.K.lparams N.lsK) KP)
       (REVERSE (MAP (interp L MM phi (consList ps (base L))) (IndSpec_classArgs SS N 0)))`
     >- simp[Abbr`vs`] >>
     qpat_assum `WellDenoted L MM phi _ (IndSpec_classTy SS N 0)`
       (assume_tac o REWRITE_RULE [IndSpec_classTy_def]) >>
     qpat_assum `interp L MM phi _ (IndSpec_classTy SS N 0) <> L.pt`
       (assume_tac o REWRITE_RULE [IndSpec_classTy_def]) >>
     drule_all_then (ACCEPT_TAC o CONJUNCT1) appList_of_wd) >>
  `CtxAgree L MM M (Level_substVal phi N.K.lparams N.lsK)
    (IndSpec_psi (NestInfo_KS N) ks) (base L) (base L) KP` by
    (qunabbrev_tac `KP` >> qunabbrev_tac `ks` >> qunabbrev_tac `ls` >>
     irule IndSpec_agree_paramsK >> metis_tac[]) >>
  `FitsVals L M (IndSpec_psi (NestInfo_KS N) ks) (base L) KP vs` by
    metis_tac[IndSpec_FitsVals_instL,FitsVals_congr2] >>
  `!e. Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e ==>
       interp L MM phi (consList ps (base L)) (Expr_liftN 0 e 0) =
       interp L M (IndSpec_psi SS ls) (envP L ps) e` by
    (rpt strip_tac >> simp[interp_liftN,shiftE_zero_zero] >>
     `interp L MM phi (consList ([]:'V list) (consList ps (base L))) e =
        interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList [] (envP L ps)) e` by
        (`IndSpec_nP SS <= LENGTH ([]:'V list) + LENGTH ps` by simp[] >>
         drule_all_then ACCEPT_TAC
           (Q.INST [`vs` |-> `[]`, `rho` |-> `base L`] IndSpec_Reader_read)) >>
     fs[consList_nil,Abbr`ls`]) >>
  qabbrev_tac `es = MAP (\e. Expr_liftN 0 e 0) N.idx` >>
  qabbrev_tac `G = interp L MM phi (consList ps (base L)) (IndSpec_famAt SS 0 es)` >>
  `vs = IndSpec_psK L SS M ls N ps G` by
    (qunabbrev_tac `G` >> qunabbrev_tac `es` >>
     simp[Abbr`vs`,IndSpec_psK_def,IndSpec_classArgsV_def,IndSpec_classArgs_def,MAP_APPEND,MAP_MAP_o,o_DEF] >>
     `MAP (\e. interp L MM phi (consList ps (base L)) (Expr_liftN 0 e 0)) (TAKE N.p N.args) =
       MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (TAKE N.p N.args)` by
       (irule MAP_CONG >> simp[] >> metis_tac[MEM_TAKE]) >>
     `MAP (\e. interp L MM phi (consList ps (base L)) (Expr_liftN 0 e 0)) (DROP N.p N.args) =
       MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP N.p N.args)` by
       (irule MAP_CONG >> simp[] >> metis_tac[MEM_DROP_IMP]) >> simp[]) >>
  `FitsVals L M (IndSpec_psi (NestInfo_KS N) ks) (base L) KP (IndSpec_psK L SS M ls N ps G)` by metis_tac[] >>
  conj_tac
  >- (qexists_tac `G` >> fs[Abbr`KP`,Abbr`ks`,Abbr`ls`]) >>
  `L.Mem G (SetLib_typeU L (IndSpec_u0 SS ls))` by
    (qunabbrev_tac `KP` >> qunabbrev_tac `ks` >> qunabbrev_tac `ls` >>
     metis_tac[IndSpec_FitsVals_psK_member]) >>
  `interp L MM phi (consList ps (base L)) (IndSpec_famAt SS 0 es) <> L.pt` by
    (qunabbrev_tac `G` >> metis_tac[SetLib_IsTy_of_mem_typeU,SetLib_IsTy_ne_pt]) >>
  `WellDenoted L MM phi (consList ps (base L)) (IndSpec_famAt SS 0 es)` by
    (qpat_x_assum `WellDenoted L MM phi _ (IndSpec_classTy SS N 0)` mp_tac >>
     simp[IndSpec_classTy_def] >> disch_tac >>
     `MEM (IndSpec_famAt SS 0 es) (IndSpec_classArgs SS N 0)` by simp[IndSpec_classArgs_def,Abbr`es`] >>
     metis_tac[WellDenoted_mkAppN]) >>
  `readEnv (IndSpec_nP SS) (shiftE 0 0 (consList ps (base L))) = ps` by
    simp[shiftE_zero_zero,readEnv_consList] >>
  `LENGTH es = IndSpec_nI SS` by simp[Abbr`es`] >>
  `FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices
     (REVERSE (MAP (interp L MM phi (consList ps (base L))) es))` by
    (qunabbrev_tac `ls` >>
     drule_all_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2) IndSpec_Reader_famAt_wd) >>
  `MAP (interp L MM phi (consList ps (base L))) es =
     MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) N.idx` by
    (simp[Abbr`es`,MAP_MAP_o,o_DEF] >> irule MAP_CONG >> simp[]) >>
  fs[IndSpec_memberIdx_def,IndSpec_idxVals_def,Abbr`ls`]
QED
