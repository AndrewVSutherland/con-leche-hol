Theory Frag_InstallInd_4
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
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3

Libs intLib

(* Lean: Fragment.IndSpec.domsBounded_of  InstallInd.lean:429 *)
Theorem IndSpec_domsBounded_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi (rho : num -> 'V) ps. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps
Proof
  rpt gen_tac >> strip_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  `SetLib L` by fs[UnivLib_def] >>
  `IndSpec_Scoped SS env` by fs[IndSpec_Ok_def] >>
  `IndSpec_NoRecDep SS` by fs[IndSpec_Scoped_def, IndSpec_NoRecDep_def] >>
  irule IndSpec_domsBounded_of_fam >> simp[IndSpec_contOk_of_plain] >>
  qexistsl_tac [`IndSpec_oneSet L SS (MAP phi SS.toIndBase.lparams)`,
                `IndSpec_oneVal L SS (MAP phi SS.toIndBase.lparams)`] >>
  simp[IndSpec_oneSet_mem_univ, IndSpec_oneVal_mem_adm, IndSpec_contOk_of_plain] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  qabbrev_tac `FF = \ls' (ps' : 'V list) (iss : 'V list). IndSpec_oneSet L SS ls'` >>
  qabbrev_tac `MX = IndSpec_M1F L SS M FF` >>
  `IndSpec_Reader L SS env M phi FF MX phi` by
    (unabbrev_all_tac >> irule IndSpec_readerF >> simp[IndSpec_adm_oneSet] >> qexists_tac `lo` >> simp[]) >>
  `EnvModel L (IndSpec_envInd SS env) MX` by
    (unabbrev_all_tac >> irule IndSpec_mIndF >> simp[IndSpec_adm_oneSet, IndSpec_oneSet_mem_typeU] >> qexists_tac `lo` >> simp[]) >>
  qabbrev_tac `G = IndSpec_fieldCtx SS c.fields` >>
  qabbrev_tac `P = SS.toIndBase.params` >>
  `CtxWD L MX phi rho (G ++ P)` by
    (`WellDenoted L MX phi rho (IndSpec_ctorType SS c)` by
       (irule IndSpec_wd_ctorType_of >> metis_tac[]) >>
     qpat_x_assum `WellDenoted _ _ _ _ _` mp_tac >>
     simp[Abbr`G`, Abbr`P`, IndSpec_ctorType_def, WellDenoted_mkPis]) >>
  `CtxWD L MX phi rho P /\
   (!ws. FitsVals L MX phi rho P ws ==> CtxWD L MX phi (consList ws rho) G)` by
     (imp_res_tac IndSpec_CtxWD_append' >> simp[]) >>
  `FitsVals L MX phi rho P ps` by
    (drule_all IndSpec_Reader_fits_params >> fs[Abbr`P`, Abbr`ls`]) >>
  `!i ff. oEL i c.fields = SOME ff ==>
      IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) ff` by
     fs[IndSpec_Scoped_def] >>
  `!i ff. oEL i (DROP (LENGTH c.fields - k) c.fields) = SOME ff ==>
      IndSpec_fieldScoped SS env (LENGTH (DROP (LENGTH c.fields - k) c.fields) - 1 - i) ff` by
    (PURE_REWRITE_TAC[oEL_DROP, LENGTH_DROP] >> rpt strip_tac >>
     qpat_x_assum `!j ff. oEL j c.fields = SOME ff ==> _`
       (qspecl_then [`LENGTH c.fields - k + i`, `ff`] mp_tac) >>
     `1 + (LENGTH c.fields - k + i) = LENGTH c.fields - k + (1 + i)` by
       CONV_TAC (AC_CONV (ADD_ASSOC, ADD_COMM)) >>
     asm_rewrite_tac[SUB_RIGHT_SUB]) >>
  `CtxWD L MX phi (consList ps rho) (IndSpec_fieldCtx SS (DROP (LENGTH c.fields - k) c.fields))` by
    (rewrite_tac[GSYM IndSpec_fieldCtx_drop] >> irule CtxWD_drop >>
     metis_tac[markerTheory.Abbrev_def]) >>
  `IndSpec_NestFit L SS M phi` by simp[IndSpec_NestFit_of_plain] >>
  `IndSpec_FitsFields L SS M ls (FF ls ps) ps (DROP (LENGTH c.fields - k) c.fields) fs` by
    (`FF ls ps = IndSpec_constFam (IndSpec_oneSet L SS ls)` by
       simp[Abbr`FF`, FUN_EQ_THM, IndSpec_constFam_def] >> simp[]) >>
  `LENGTH (DROP (LENGTH c.fields - k) c.fields) = k` by
    simp[LENGTH_DROP, SUB_SUB, LESS_IMP_LESS_OR_EQ] >>
  `FitsVals L MX phi (consList ps rho) (IndSpec_fieldCtx SS (DROP (LENGTH c.fields - k) c.fields)) fs` by
    (mp_tac (Q.INST [`fields` |-> `DROP (LENGTH c.fields - k) c.fields`,
                     `M'` |-> `MX`, `phi'` |-> `phi`, `vs` |-> `fs`]
       (INST_TYPE (map (fn a => a |-> mk_vartype "'V")
         (type_vars_in_term (concl IndSpec_Reader_fits_fieldCtx))) IndSpec_Reader_fits_fieldCtx)) >>
     fs[Abbr`P`, Abbr`ls`, SUB_RIGHT_SUB] >> simp[]) >>
  `LENGTH fs = k` by
    (`LENGTH fs = LENGTH (DROP (LENGTH c.fields - k) c.fields)` by
       metis_tac[IndSpec_FitsFields_length] >> fs[LENGTH_DROP, SUB_SUB, LESS_IMP_LESS_OR_EQ]) >>
  qabbrev_tac `ii = LENGTH c.fields - (k + 1)` >>
  `ii + 1 = LENGTH c.fields - k /\ LENGTH c.fields - 1 - ii = k` by
    (qpat_x_assum `k < LENGTH c.fields` mp_tac >> simp[Abbr`ii`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> numLib.ARITH_TAC) >>
  `oEL ii G = SOME (IndSpec_fieldDom SS k f)` by simp[Abbr`G`, IndSpec_fieldCtx_getElemQ] >>
  `IndSpec_fieldScoped SS env k f` by metis_tac[] >>
  qabbrev_tac `D = DROP (ii + 1) G` >>
  `FitsVals L MX phi (consList ps rho) D fs` by
    simp[Abbr`D`, Abbr`G`, IndSpec_fieldCtx_drop] >>
  `LENGTH D = LENGTH fs` by simp[Abbr`D`, Abbr`G`, IndSpec_length_fieldCtx, LENGTH_DROP] >>
  `!ws. FitsVals L MX phi rho P ws ==> CtxWD L MX phi (consList ws rho) D` by
    (simp[Abbr`D`] >> metis_tac[CtxWD_drop]) >>
  `CtxWD L MX phi rho (D ++ P)` by metis_tac[IndSpec_CtxWD_append_of] >>
  `FitsVals L MX phi rho (D ++ P) (fs ++ ps)` by simp[FitsVals_append] >>
  `Sat L MX phi (D ++ P) (consList (fs ++ ps) rho)` by metis_tac[Sat_of_fits] >>
  `IndSpec_u0 SS ls = Level_eval phi SS.toIndBase.sort` by
    (simp[Abbr`ls`] >> metis_tac[IndSpec_Reader_u0_eq, IndSpec_Scoped_def]) >>
  `!v. IndSpec_FieldBound lo SS v ==> Level_eval phi v <= IndSpec_u0 SS ls` by
    (rw[IndSpec_FieldBound_def] >-
      (`Level_eval phi SS.toIndBase.sort = 0` by metis_tac[LevelOracle_def, Level_eval_def] >>
       metis_tac[IndSpec_u0_ne_zero]) >>
     metis_tac[LevelOracle_def]) >>
  `!x v. IndSpec_FieldBound lo SS v ==> L.Mem x (L.univv (Level_eval phi v)) ==>
      L.Mem x (L.univv (IndSpec_u0 SS ls))` by metis_tac[SetLib_def] >>
  Cases_on `f` >> simp[]
  >- (
    rename1 `Field_ordinary e` >>
    `?s v. Infer lo (IndSpec_envInd SS env) (D ++ P) e s /\
           Red lo (IndSpec_envInd SS env) (D ++ P) s (Expr_sort v) /\
           IndSpec_FieldBound lo SS v` by
      (fs[IndSpec_fieldDom_def, Abbr`D`, Abbr`P`, Abbr`G`, IndSpec_Ok_def] >>
       qpat_x_assum `!cc. MEM cc SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >>
       simp[] >> strip_tac >>
       qpat_x_assum `!i A. oEL i (IndSpec_fieldCtx SS c.fields) = SOME A ==> _`
         (qspecl_then [`ii`, `e`] mp_tac) >> simp[] >> rpt strip_tac >> qexistsl_tac [`s`, `v`] >> simp[]) >>
    `?v. IndSpec_FieldBound lo SS v /\
         L.Mem (interp L MX phi (consList fs (consList ps rho)) e) (L.univv (Level_eval phi v))` by
       (qexists_tac `v` >> simp[] >> PURE_REWRITE_TAC[GSYM consList_append] >>
        drule_all IndSpec_univ_of_sort_of >> simp[]) >>
    `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k) e` by fs[IndSpec_fieldScoped_def] >>
    `interp L MX phi (consList fs (consList ps rho)) e =
       interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) e` by
       (simp[Abbr`ls`] >> irule IndSpec_Reader_read >> simp[] >>
        qexistsl_tac [`FF`, `env`, `IndSpec_nP SS + k`] >> simp[ADD_COMM]) >>
    metis_tac[]) >>
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `oEL t tele = SOME TT` >>
  rename1 `Field_reflexive tele es` >>
  `!ws ws'. FitsVals L MX phi rho P ws ==>
     FitsVals L MX phi (consList ws rho) D ws' ==>
     CtxWD L MX phi (consList ws' (consList ws rho)) tele` by
    (rpt strip_tac >>
     `WellDenoted L MX phi (consList ws' (consList ws rho))
        (IndSpec_fieldDom SS k (Field_reflexive tele es))` by
        (irule IndSpec_CtxWD_getElemQ >> simp[] >>
         (qexistsl_tac [`G`, `ii`] ORELSE qexistsl_tac [`ii`, `G`]) >>
         fs[Abbr`D`] >> simp[]) >>
     qpat_x_assum `WellDenoted _ _ _ _ _` mp_tac >>
     simp[IndSpec_fieldDom_def, WellDenoted_mkPis]) >>
  `!j A. oEL j tele = SOME A ==>
       Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - j)) A` by
     fs[IndSpec_fieldScoped_def] >>
  `CtxAgree L MX M phi (IndSpec_psi SS ls) (consList fs (consList ps rho)) (consList fs (envP L ps)) tele` by
    (simp[Abbr`ls`] >> irule IndSpec_Reader_agree_tele >> simp[] >> qexistsl_tac [`FF`, `env`] >> simp[ADD_COMM] >>
     qpat_x_assum `!j A. oEL j tele = SOME A ==> _` mp_tac >> simp[ADD_COMM]) >>
  qabbrev_tac `B = DROP (t + 1) tele` >>
  `FitsVals L MX phi (consList fs (consList ps rho)) B ys` by
    metis_tac[IndSpec_CtxAgree_drop, FitsVals_congr2, markerTheory.Abbrev_def] >>
  `LENGTH ys = LENGTH B` by metis_tac[FitsVals_length] >>
  `?s v. Infer lo (IndSpec_envInd SS env) (B ++ D ++ P) TT s /\
         Red lo (IndSpec_envInd SS env) (B ++ D ++ P) s (Expr_sort v) /\
         IndSpec_FieldBound lo SS v` by
    (fs[IndSpec_Ok_def, Abbr`B`, Abbr`D`, Abbr`P`, Abbr`G`] >>
     qpat_x_assum `!cc. MEM cc SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >>
     simp[] >> strip_tac >>
     qpat_x_assum `!i tele es. oEL i c.fields = SOME (Field_reflexive tele es) ==> _`
       (qspecl_then [`ii`, `tele`, `es`] mp_tac) >> simp[] >>
     disch_then (qspecl_then [`t`, `TT`] mp_tac) >> simp[] >>
     rpt strip_tac >> qexistsl_tac [`s`, `w`] >> simp[]) >>
  `!ws. FitsVals L MX phi rho P ws ==> CtxWD L MX phi (consList ws rho) (B ++ D)` by
    (rpt strip_tac >> irule IndSpec_CtxWD_append_of >> simp[] >>
     metis_tac[CtxWD_drop, markerTheory.Abbrev_def]) >>
  `CtxWD L MX phi rho ((B ++ D) ++ P)` by metis_tac[IndSpec_CtxWD_append_of] >>
  `FitsVals L MX phi rho ((B ++ D) ++ P) ((ys ++ fs) ++ ps)` by
    simp[FitsVals_append] >>
  `Sat L MX phi (B ++ D ++ P) (consList ((ys ++ fs) ++ ps) rho)` by
    metis_tac[Sat_of_fits, APPEND_ASSOC] >>
  `?v. IndSpec_FieldBound lo SS v /\
       L.Mem (interp L MX phi (consList (ys ++ fs) (consList ps rho)) TT) (L.univv (Level_eval phi v))` by
    (qexists_tac `v` >> simp[] >> PURE_REWRITE_TAC[GSYM consList_append] >>
     drule_all IndSpec_univ_of_sort_of >> simp[]) >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT` by metis_tac[] >>
  `interp L MX phi (consList (ys ++ fs) (consList ps rho)) TT =
     interp L M (IndSpec_psi SS ls) (consList (ys ++ fs) (envP L ps)) TT` by
    (simp[Abbr`ls`] >> irule IndSpec_Reader_read >> simp[] >>
     qexistsl_tac [`FF`, `env`, `IndSpec_nP SS + k + (LENGTH tele - 1 - t)`] >>
     simp[] >> qpat_x_assum `LENGTH ys = LENGTH B` mp_tac >>
     simp[Abbr`B`, LENGTH_DROP] >> POP_ASSUM_LIST (K ALL_TAC) >> numLib.ARITH_TAC) >>
  metis_tac[consList_append]
QED
