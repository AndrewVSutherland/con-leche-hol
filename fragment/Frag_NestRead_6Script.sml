Theory Frag_NestRead_6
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
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4
  Frag_NestRead_5

(* Lean: Fragment.IndSpec.Reader.classCtorApp_eq  NestRead.lean:1097 *)
Theorem IndSpec_Reader_classCtorApp_eq:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==> SS.nest = SOME N ==>
  IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N ==> IndSpec_Scoped (NestInfo_KS N) env ==>
  (!j c. oEL j N.K.ctors = SOME c ==> !ls'. M c.name ls' = IndSpec_ctorSet L (NestInfo_KS N) M ls' j c) ==>
  (!j c. oEL j N.K.ctors = SOME c ==> IS_SOME (Env_findQ env c.name)) ==>
  ~IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==>
  !j c. oEL j N.K.ctors = SOME c ==>
  !oo nIh ihsE fs os ps rho. LENGTH ihsE = nIh ==> LENGTH fs = LENGTH (IndSpec_classCtor SS N c).fields ==>
  LENGTH os = oo ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  IndSpec_ClassFits L SS M (MAP phi SS.toIndBase.lparams) N (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) (\x. T) ps (IndSpec_classCtor SS N c).fields fs ==>
  interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho))))
    (Expr_mkAppN (Expr_const c.name N.lsK)
      (IndSpec_classArgs SS N (nIh + LENGTH (IndSpec_classCtor SS N c).fields + oo) ++ Expr_varsAt nIh (LENGTH (IndSpec_classCtor SS N c).fields))) =
  L.tag j (L.tuple (REVERSE fs))
Proof
  let
    val ls = ``MAP (phi:string -> num) (SS:IndSpec).toIndBase.lparams``
    val ks = ``NestInfo_KS (N:NestInfo)``
    val lsK = ``IndSpec_lsK SS ^ls N``
    val psiK = ``IndSpec_psi ^ks ^lsK``
    val member = ``IndSpec_Fam (L:'V lib) SS M ^ls ps (IndSpec_memberIdx L SS M ^ls N ps)``
    val psK = ``IndSpec_psK (L:'V lib) SS M ^ls N ps ^member``
  in
    rpt (gen_tac ORELSE disch_tac) >>
    `SetLib L` by fs[IndLib_def, UnivLib_def] >>
    `MEM c N.K.ctors` by (fs[oEL_THM, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
    `LENGTH N.lsK = LENGTH N.K.lparams /\ LENGTH N.args + 1 = NestInfo_nPK N` by
      (qpat_x_assum `IndSpec_Scoped SS env` (mp_tac o REWRITE_RULE[IndSpec_Scoped_def, IndSpec_NestScoped_def]) >>
       disch_then (mp_tac o Q.SPEC `N` o last o CONJUNCTS) >> simp[]) >>
    `LENGTH fs = LENGTH c.fields` by fs[IndSpec_classCtor_def, IndSpec_length_classFields] >>
    `~IndSpec_z ^ks ^lsK` by metis_tac[IndSpec_NestFacts_z_eq] >>
    `IndSpec_M1 L ^ks M = M` by
      (qpat_x_assum `IndSpec_NestFacts L SS M ^ls N` (assume_tac o CONJUNCT1 o REWRITE_RULE[IndSpec_NestFacts_def]) >>
       rw[FUN_EQ_THM, IndSpec_M1_def, IndSpec_M1F_def, GSYM IndSpec_famSet_def,
          NestInfo_KS_def, IndBase_spec_def] >>
       IF_CASES_TAC >> fs[NestInfo_KS_def, IndBase_spec_def] >> metis_tac[]) >>
    `L.Mem ^member (L.univv (IndSpec_u0 SS ^ls))` by simp[IndSpec_Fam_mem_univ] >>
    `IndSpec_adm L SS ^ls ^member = ^member` by metis_tac[IndSpec_Reader_def] >>
    `L.Mem ^member (SetLib_typeU L (IndSpec_u0 SS ^ls))` by
      (mp_tac (Q.SPECL [`SS`, `^ls`, `^member`]
         (MATCH_MP IndSpec_adm_mem_typeU (ASSUME ``IndLib (L:'V lib)``))) >> simp[]) >>
    `FitsVals L M ^psiK (base L) (^ks).toIndBase.params ^psK` by
      metis_tac[IndSpec_NestFacts_def] >>
    `LENGTH ^psK = IndSpec_nP ^ks` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
    `IndSpec_FitsFields L ^ks M ^lsK (IndSpec_Fam L ^ks M ^lsK ^psK) ^psK c.fields fs` by
      (let
         val rule0 = UNDISCH_ALL (Q.SPECL [`SS`, `M`, `^ls`, `N`, `env`]
           (MATCH_MP IndSpec_ClassFits_iff (ASSUME ``IndLib (L:'V lib)``)))
         val rule1 = UNDISCH_ALL (Q.SPECL [`^member`, `\x:'V. T`, `ps`] (UNDISCH (Q.SPEC `c` rule0)))
         val rule2 = Q.SPEC `IndSpec_Fam L ^ks M ^lsK ^psK` rule1
       in
         mp_tac rule2 >> impl_tac >- simp[] >>
         disch_then (mp_tac o Q.SPECL [`c.fields`, `0`]) >> simp[] >>
         disch_then (mp_tac o Q.SPEC `fs`) >> fs[IndSpec_classCtor_def]
       end) >>
    `MAP ^psiK (^ks).toIndBase.lparams = ^lsK` by
      (rw[IndSpec_psi_def] >> irule IndSpec_map_valOf_eq >>
       conj_tac >- fs[IndSpec_Scoped_def] >>
       simp[IndSpec_lsK_def, NestInfo_KS_def, IndBase_spec_def]) >>
    `IndSpec_Reader L ^ks env M ^psiK (IndSpec_Fam L ^ks M) M ^psiK` by
      (simp[IndSpec_Reader_def, AgreeOn_def, GSYM IndSpec_famSet_def] >>
       conj_tac >-
         fs[IndSpec_NestFacts_def, NestInfo_KS_def, IndBase_spec_def] >>
       rpt strip_tac >> irule IndSpec_adm_Fam_of >> simp[] >>
       metis_tac[IndSpec_NestFacts_def, IndSpec_NestFacts_contOkK]) >>
    `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped ^ks env (LENGTH c.fields - 1 - i) f` by
      (qpat_x_assum `IndSpec_Scoped ^ks env` (mp_tac o REWRITE_RULE[IndSpec_Scoped_def]) >>
       simp[NestInfo_KS_def, IndBase_spec_def] >> metis_tac[]) >>
    `!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
        IndSpec_IdxFitAt L ^ks M ^psiK ^psK (IndSpec_earlier fs k) f` by
      (rpt strip_tac >>
       `NestInfo_Positive N` by fs[IndSpec_NestFacts_def] >>
       mp_tac (Q.SPECL [`c.fields`, `0`]
          (MATCH_MP (Q.SPEC `c` (MATCH_MP (Q.SPEC `N` IndSpec_positive_field)
               (ASSUME ``NestInfo_Positive N``))) (ASSUME ``MEM c N.K.ctors``))) >>
       simp[] >> disch_then (mp_tac o Q.SPECL [`LENGTH c.fields - 1 - k`, `f`]) >>
       Cases_on `f` >> simp[IndSpec_IdxFitAt_def] >>
       strip_tac >> simp[IndSpec_idxVals_def, FitsVals_def, NestInfo_KS_def, IndBase_spec_def] >>
       fs[NestInfo_Positive_def, FitsVals_def]) >>
    `FitsVals L M ^psiK (consList ^psK (base L)) (IndSpec_fieldCtx ^ks c.fields) fs` by
      (irule IndSpec_Reader_fits_fieldCtx_of_idx >> asm_simp_tac bool_ss [] >>
       qexistsl_tac [`IndSpec_Fam L ^ks M`, `M`, `env`, `^psiK`] >> asm_simp_tac bool_ss []) >>
    `FitsVals L M ^psiK (base L) (IndSpec_fieldCtx ^ks c.fields ++ (^ks).toIndBase.params) (fs ++ ^psK)` by
      (`LENGTH fs = LENGTH (IndSpec_fieldCtx ^ks c.fields)` by simp[IndSpec_length_fieldCtx] >>
       let
         val iff = MP (Q.SPECL [`M`, `^psiK`, `base L`, `IndSpec_fieldCtx ^ks c.fields`,
                               `(^ks).toIndBase.params`, `fs`, `^psK`]
                  (MATCH_MP FitsVals_append (ASSUME ``SetLib (L:'V lib)``)))
               (ASSUME ``LENGTH (fs:'V list) = LENGTH (IndSpec_fieldCtx ^ks c.fields)``)
       in
         match_mp_tac (iffRL iff) >> conj_tac >> first_assum ACCEPT_TAC
       end) >>
    `LENGTH (ihsE ++ fs ++ os) = nIh + LENGTH (IndSpec_classCtor SS N c).fields + oo` by simp[] >>
    `MAP (interp L M' phi' (consList ihsE (consList fs (consList os (consList ps rho)))))
       (IndSpec_classArgs SS N (nIh + LENGTH (IndSpec_classCtor SS N c).fields + oo)) =
       IndSpec_classArgsV L SS M ^ls N ps ^member` by
      (`consList ihsE (consList fs (consList os (consList ps rho))) =
          consList (ihsE ++ fs ++ os) (consList ps rho)` by MATCH_ACCEPT_TAC IndSpec_consList_three >>
       pop_assum SUBST1_TAC >> irule IndSpec_Reader_classArgs_read >>
       simp[] >> qexists_tac `env` >> simp[]) >>
    `MAP (Level_eval phi') N.lsK = ^lsK` by metis_tac[IndSpec_Reader_lsK_eq] >>
    `M' c.name ^lsK = IndSpec_ctorSet L ^ks M ^lsK j c` by
      metis_tac[IndSpec_Reader_def, AgreeOn_def] >>
    `IndSpec_classArgsV L SS M ^ls N ps ^member ++ REVERSE fs = REVERSE (fs ++ ^psK)` by simp[IndSpec_psK_def] >>
    qpat_x_assum `LENGTH fs = LENGTH (IndSpec_classCtor SS N c).fields`
      (assume_tac o MATCH_MP readEnv_consList) >>
    qpat_x_assum `LENGTH ihsE = nIh`
      (assume_tac o MATCH_MP shiftE_consList') >>
    asm_simp_tac bool_ss [interp_mkAppN_appList, interp_const, MAP_APPEND, interp_varsAt] >>
    asm_simp_tac bool_ss [IndSpec_ctorSet_def, appList_lamCtx] >>
    once_rewrite_tac[consList_append] >>
    qpat_x_assum `LENGTH fs = LENGTH c.fields`
      (fn th => simp[MATCH_MP readEnv_consList th, IndSpec_ctorVal_def, IndSpec_KS_tagOf])
  end
QED
