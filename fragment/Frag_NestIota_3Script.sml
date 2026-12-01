Theory Frag_NestIota_3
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
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2

(* Lean: Fragment.IndSpec.wdFieldCtx_of_minorTyK  NestIota.lean:521 *)
Theorem IndSpec_wdFieldCtx_of_minorTyK:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' c j os ps rho. (LENGTH os = ((2 + IndSpec_n SS) + j)) ==>
  WellDenoted L M' phi' (consList os (consList ps rho)) (IndSpec_minorTyK SS N c j) ==>
  CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  fs[IndSpec_minorTyK_def, WellDenoted_mkPis] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  fs[IndSpec_fieldCtxAt_def] >> metis_tac[CtxWD_liftCtx_liftN]
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_extrasN  NestIota.lean:534 *)
Theorem IndSpec_Reader2_agree_extrasN:
  IndLib (L : 'V lib) ==>
  !env SS N M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader2 L env SS M phi M1 phi1 ==>
  IndSpec_Reader2 L env SS M phi M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (SS.nest = SOME N) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (Env_findQ env SS.toIndBase.name = NONE) ==> (!j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env
    c.name)) ==> !ps rho1 rho2. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi
    SS.toIndBase.lparams) N ps) ==> IndSpec_NestFit L SS M phi ==> (!c. MEM c SS.toIndBase.ctors ==> CtxWD L
    M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields)) ==> CtxWD L M2 phi2 (consList ps rho2)
    (IndSpec_extrasN SS N) ==> CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2)
    (IndSpec_extrasN SS N)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
   IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2`
    by fs[IndSpec_Reader2_def] >>
  fs[IndSpec_extrasN_def, APPEND_ASSOC] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  `CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2)
      [IndSpec_motiveTy1 SS N; IndSpec_motiveTy SS]` by (
    irule CtxAgree_of_cons >> simp[] >> conj_tac
    >- (Cases >> simp[FitsVals_def] >> Cases_on `t` >>
        simp[FitsVals_def, consList_def] >> strip_tac >>
        imp_res_tac IndSpec_Reader_read_motiveTy1 >> fs[IndSpec_RecAgree_def])
    >> irule CtxAgree_of_cons >> simp[CtxAgree_def, oEL_def] >>
    Cases >> simp[FitsVals_def,consList_def] >>
    imp_res_tac IndSpec_Reader_read_motiveTy >> fs[IndSpec_RecAgree_def]) >>
  irule CtxAgree_append >> simp[] >>
  rpt strip_tac >>
  `LENGTH ws = 2` by metis_tac[FitsVals_length, DECIDE ``SUC (SUC 0) = 2``, LENGTH] >>
  Cases_on `ws` >> fs[] >> Cases_on `t` >> fs[] >> Cases_on `t'` >> fs[] >>
  rename1 `FitsVals L M1 phi1 (consList ps rho1) _ [m1;m]` >>
  `FitsVals L M2 phi2 (consList ps rho2)
       [IndSpec_motiveTy1 SS N; IndSpec_motiveTy SS] [m1;m]`
    by metis_tac[FitsVals_congr2] >>
  `CtxWD L M2 phi2 (consList [m1;m] (consList ps rho2))
    (IndSpec_minorsCtxK SS N ++ IndSpec_minorsCtxN SS)` by metis_tac[] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  `CtxAgree L M1 M2 phi1 phi2 (consList [m1;m] (consList ps rho1))
    (consList [m1;m] (consList ps rho2)) (IndSpec_minorsCtxN SS)` by (
    qpat_assum `IndLib L` (fn h => qspecl_then [`M1`,`M2`,`phi1`,`phi2`, `IndSpec_minorTyN SS`,
       `\c j. oEL j SS.toIndBase.ctors = SOME c`, `[m1;m]`,`ps`,`rho1`,`rho2`] mp_tac (MATCH_MP IndSpec_agree_ctxFrom h)) >>
    BETA_TAC >>
    impl_tac
    >- (rpt strip_tac >>
        `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
        metis_tac[IndSpec_Reader2_agree_minorTyN]) >>
    disch_then (qspecl_then [`SS.toIndBase.ctors`,`0`] mp_tac) >>
    impl_tac >- simp[] >>
    disch_then (qspec_then `[]` mp_tac) >>
    simp[consList_nil, GSYM IndSpec_minorsCtxN_eq]) >>
  irule CtxAgree_append >> simp[] >> rpt strip_tac >>
  `FitsVals L M2 phi2 (consList [m1;m] (consList ps rho2)) (IndSpec_minorsCtxN SS) ws`
     by metis_tac[FitsVals_congr2] >>
  `LENGTH ws = IndSpec_n SS` by metis_tac[FitsVals_length, IndSpec_length_minorsCtxN] >>
  `CtxWD L M2 phi2 (consList (ws ++ [m1;m]) (consList ps rho2)) (IndSpec_minorsCtxK SS N)`
    by (simp[consList_append] >> metis_tac[]) >>
  ONCE_REWRITE_TAC [GSYM consList_append] >>
  qpat_assum `IndLib L` (fn h => qspecl_then [`M1`,`M2`,`phi1`,`phi2`, `IndSpec_minorTyK SS N`,
       `\c j. oEL j N.K.ctors = SOME c`, `ws ++ [m1;m]`,`ps`,`rho1`,`rho2`] mp_tac (MATCH_MP IndSpec_agree_ctxFrom h)) >>
    BETA_TAC >>
  impl_tac
  >- (rpt strip_tac >>
      `LENGTH (minsE ++ (ws ++ [m1;m])) = 2 + IndSpec_n SS + j'` by
         (simp[] >> decide_tac) >>
      `WellDenoted L M2 phi2 (consList (minsE ++ (ws ++ [m1;m])) (consList ps rho2))
        (IndSpec_minorTyK SS N c j')` by (ONCE_REWRITE_TAC [consList_append] >> first_assum ACCEPT_TAC) >>
      `CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)`
        by metis_tac[IndSpec_wdFieldCtx_of_minorTyK] >>
      metis_tac[IndSpec_Reader2_agree_minorTyK]) >>
  disch_then (qspecl_then [`N.K.ctors`,`0`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `[]` mp_tac) >>
  simp[consList_nil, GSYM IndSpec_minorsCtxK_eq]
QED

(* Lean: Fragment.IndSpec.fits_extrasN_split  NestIota.lean:611 *)
Theorem IndSpec_fits_extrasN_split:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' rho vs. FitsVals L M' phi' rho (IndSpec_extrasN SS N) vs ==>
  ?minsK mins m1 m. (vs = ((minsK ++ mins) ++ [m1; m])) /\ ((LENGTH minsK = NestInfo_nK N) /\ (LENGTH mins =
    IndSpec_n SS))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  drule_all FitsVals_length >>
  simp[IndSpec_length_extrasN, IndSpec_oN_def] >> strip_tac >>
  `NestInfo_nK N <= LENGTH vs` by decide_tac >>
  drule IndSpec_exists_split >> strip_tac >> gvs[] >>
  `IndSpec_n SS <= LENGTH l2` by decide_tac >>
  drule IndSpec_exists_split >> strip_tac >> gvs[] >>
  `LENGTH l2' = 2` by decide_tac >>
  Cases_on `l2'` >> fs[] >> Cases_on `t` >> fs[] >>
  Cases_on `t'` >> fs[] >> metis_tac[APPEND_ASSOC]
QED

Theorem nest_iota_recCtxN_append:
  IndSpec_recCtxN SS N =
     (((IndSpec_famVars SS (IndSpec_oN SS N) :: IndSpec_indicesAt SS (IndSpec_oN SS N)) ++
       IndSpec_extrasN SS N) ++ SS.toIndBase.params)
Proof
  simp[IndSpec_recCtxN_def, APPEND_ASSOC]
QED

Theorem nest_iota_rec1Ctx_append:
  IndSpec_rec1Ctx SS N =
      ((IndSpec_classTy SS N (IndSpec_oN SS N) :: IndSpec_extrasN SS N) ++ SS.toIndBase.params)
Proof
  simp[IndSpec_rec1Ctx_def]
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_recCtxN  NestIota.lean:627 *)
Theorem IndSpec_Reader2_agree_recCtxN:
  IndLib (L : 'V lib) ==>
  !env SS N M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader2 L env SS M phi M1 phi1 ==>
  IndSpec_Reader2 L env SS M phi M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (SS.nest = SOME N) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (Env_findQ env SS.toIndBase.name = NONE) ==> (!j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env
    c.name)) ==> !rho1 rho2. (!ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) ==> (!c. MEM c
    SS.toIndBase.ctors ==> !ps. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> CtxWD L M2 phi2 (consList ps rho2)
    (IndSpec_fieldCtx SS c.fields)) ==> CtxWD L M2 phi2 rho2 (IndSpec_recCtxN SS N) ==> CtxAgree L M1 M2 phi1
    phi2 rho1 rho2 (IndSpec_recCtxN SS N)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
   IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2`
    by fs[IndSpec_Reader2_def] >>
  `CtxAgree L M1 M2 phi1 phi2 rho1 rho2 SS.toIndBase.params`
    by metis_tac[IndSpec_Reader_agree_params2] >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of] >>
  RULE_ASSUM_TAC (ONCE_REWRITE_RULE [nest_iota_recCtxN_append]) >>
  ONCE_REWRITE_TAC [nest_iota_recCtxN_append] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  irule CtxAgree_append >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
  rename1 `FitsVals L M1 phi1 rho1 SS.toIndBase.params ps` >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)`
    by metis_tac[] >>
  `FitsVals L M2 phi2 rho2 SS.toIndBase.params ps` by metis_tac[FitsVals_congr2] >>
  `CtxWD L M2 phi2 (consList ps rho2) ((IndSpec_famVars SS (IndSpec_oN SS N) :: IndSpec_indicesAt SS (IndSpec_oN SS N)) ++ IndSpec_extrasN SS N)` by metis_tac[] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  `CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2)
    (IndSpec_extrasN SS N)` by metis_tac[IndSpec_Reader2_agree_extrasN] >>
  irule CtxAgree_append >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
  rename1 `FitsVals L M1 phi1 (consList ps rho1) (IndSpec_extrasN SS N) os` >>
  `LENGTH os = IndSpec_oN SS N` by metis_tac[FitsVals_length, IndSpec_length_extrasN] >>
  irule CtxAgree_of_cons >> simp[] >> conj_tac
  >- (rpt strip_tac >>
    rename1 `FitsVals L M1 phi1 _ (IndSpec_indicesAt SS _) isv` >>
    `FitsVals L M1 phi1 (consList ps rho1) SS.toIndBase.indices isv` by (
      qpat_x_assum `FitsVals L M1 phi1 _ (IndSpec_indicesAt SS _) isv` mp_tac >>
      simp[IndSpec_indicesAt_def, FitsVals_liftCtx_liftN]) >>
    `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
      SS.toIndBase.indices isv` by metis_tac[IndSpec_Reader_fits_indices] >>
    metis_tac[IndSpec_Reader_read_famVars]) >>
  rw[CtxAgree_def, IndSpec_indicesAt_def, Expr_liftCtx_getElemQ] >>
  gvs[AllCaseEqs()] >>
  rename1 `oEL i SS.toIndBase.indices = SOME A` >>
  `LENGTH vs = LENGTH SS.toIndBase.indices - 1 - i` by (
    drule_all FitsVals_length >>
    simp[LENGTH_DROP, Expr_length_liftCtx] >> decide_tac) >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + (IndSpec_nI SS - 1 - i)) A`
    by metis_tac[IndSpec_Scoped_def] >>
  `IndSpec_nP SS + (IndSpec_nI SS - 1 - i) <= LENGTH vs + LENGTH ps`
    by (fs[IndSpec_nI_def] >> decide_tac) >>
  `LENGTH SS.toIndBase.indices - (i + 1) = LENGTH vs` by decide_tac >>
  qpat_x_assum `LENGTH SS.toIndBase.indices - (i + 1) = LENGTH vs`
    (fn h => PURE_REWRITE_TAC [h]) >>
  simp[interp_liftCtx_liftN_entry] >> metis_tac[IndSpec_Reader_read2]
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_rec1Ctx  NestIota.lean:675 *)
Theorem IndSpec_Reader2_agree_rec1Ctx:
  IndLib (L : 'V lib) ==>
  !env SS N M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader2 L env SS M phi M1 phi1 ==>
  IndSpec_Reader2 L env SS M phi M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (SS.nest = SOME N) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (Env_findQ env SS.toIndBase.name = NONE) ==> (!j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env
    c.name)) ==> !rho1 rho2. (!ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) ==> (!c. MEM c
    SS.toIndBase.ctors ==> !ps. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> CtxWD L M2 phi2 (consList ps rho2)
    (IndSpec_fieldCtx SS c.fields)) ==> CtxWD L M2 phi2 rho2 (IndSpec_rec1Ctx SS N) ==> CtxAgree L M1 M2 phi1
    phi2 rho1 rho2 (IndSpec_rec1Ctx SS N)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
   IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2`
    by fs[IndSpec_Reader2_def] >>
  `CtxAgree L M1 M2 phi1 phi2 rho1 rho2 SS.toIndBase.params`
    by metis_tac[IndSpec_Reader_agree_params2] >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of] >>
  RULE_ASSUM_TAC (ONCE_REWRITE_RULE [nest_iota_rec1Ctx_append]) >>
  ONCE_REWRITE_TAC [nest_iota_rec1Ctx_append] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  irule CtxAgree_append >> simp[] >> rpt strip_tac >>
  rename1 `FitsVals L M1 phi1 rho1 SS.toIndBase.params ps` >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)`
    by metis_tac[] >>
  `FitsVals L M2 phi2 rho2 SS.toIndBase.params ps` by metis_tac[FitsVals_congr2] >>
  `CtxWD L M2 phi2 (consList ps rho2) (IndSpec_classTy SS N (IndSpec_oN SS N) :: IndSpec_extrasN SS N)` by metis_tac[] >>
  `CtxWD L M2 phi2 (consList ps rho2) (IndSpec_extrasN SS N)` by metis_tac[CtxWD_cons] >>
  `CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2)
    (IndSpec_extrasN SS N)` by metis_tac[IndSpec_Reader2_agree_extrasN] >>
  irule CtxAgree_of_cons >> simp[] >> rpt strip_tac >>
  rename1 `FitsVals L M1 phi1 (consList ps rho1) (IndSpec_extrasN SS N) os` >>
  `LENGTH os = IndSpec_oN SS N` by metis_tac[FitsVals_length, IndSpec_length_extrasN] >>
  imp_res_tac IndSpec_Reader_classTy_fit >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.wd_minors_of_extrasN  NestIota.lean:707 *)
Theorem IndSpec_wd_minors_of_extrasN:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' ps m1 m mins rho. CtxWD L M' phi' (consList ps rho) (IndSpec_extrasN SS N) ==>
  L.Mem m (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) ==>
  L.Mem m1 (interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==>
  FitsVals L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
  (CtxWD L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) /\ CtxWD L M' phi' (consList
    (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N))
Proof
  rpt strip_tac >>
  `FitsVals L M' phi' (consList ps rho)
    [IndSpec_motiveTy1 SS N; IndSpec_motiveTy SS] [m1;m]`
    by simp[FitsVals_def, consList_def] >>
  fs[IndSpec_extrasN_def, APPEND_ASSOC] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  `CtxWD L M' phi' (consList [m1;m] (consList ps rho))
      (IndSpec_minorsCtxK SS N ++ IndSpec_minorsCtxN SS)` by metis_tac[] >>
  drule_all IndSpec_CtxWD_append' >>
  simp[consList_append] >> metis_tac[]
QED
