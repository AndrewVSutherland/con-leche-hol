Theory Frag_InstallIota_7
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
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6

Theorem install_iota_split:
  !xs a b d. LENGTH xs = a + 1 + b + d ==>
  ?ps m' mins isv. xs = REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE isv /\
    LENGTH ps = a /\ LENGTH mins = b /\ LENGTH isv = d
Proof
  rpt strip_tac >>
  Cases_on `DROP a xs` >- (
    qpat_x_assum `DROP a xs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[] >> decide_tac) >>
  `LENGTH t = b + d` by (
    qpat_x_assum `DROP a xs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[] >> decide_tac) >>
  qexistsl_tac [`REVERSE (TAKE a xs)`, `h`, `REVERSE (TAKE b t)`, `REVERSE (DROP b t)`] >>
  `a <= LENGTH xs /\ b <= LENGTH t` by decide_tac >> simp[] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND,TAKE_DROP] >>
  qpat_x_assum `DROP a xs = _` (fn th =>
    ACCEPT_TAC (SYM (REWRITE_RULE [th] (Q.SPECL [`a`,`xs`] TAKE_DROP))))
QED

Theorem install_iota_split_ctor:
  !ys a b. LENGTH ys = a + b ==>
  ?ps fs. ys = REVERSE ps ++ REVERSE fs /\ LENGTH ps = a /\ LENGTH fs = b
Proof
  rpt strip_tac >> qexistsl_tac [`REVERSE (TAKE a ys)`,`REVERSE (DROP a ys)`] >>
  `a <= LENGTH ys` by decide_tac >> simp[]
QED

Theorem install_iota_ctx:
  SetLib L ==> LevelOracle lo ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  CtxWD L M phi (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)
Proof
  rpt disch_tac >>
  `?TT. Infer lo env [] (IndSpec_indType SS) TT` by (gvs[IndSpec_Ok_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `InferSem L env M phi [] (IndSpec_indType SS) TT` by
    (irule infer_sound >> metis_tac[]) >>
  `WellDenoted L M phi (base L) (IndSpec_indType SS)` by (
    qpat_x_assum `InferSem _ _ _ _ _ _ _` mp_tac >>
    simp[InferSem_def,Sat_nil]) >>
  qpat_x_assum `WellDenoted L M phi _ _` mp_tac >>
  simp[IndSpec_indType_def,WellDenoted_mkPis]
QED

Theorem install_iota_piBody:
  LENGTH ps = IndSpec_nP SS ==> LENGTH fs = LENGTH c.fields ==>
  piBodyV rho (Expr_instL SS.toIndBase.lparams usj (IndSpec_ctorType SS c))
    (REVERSE ps ++ REVERSE fs) =
  SOME (Expr_instL SS.toIndBase.lparams usj (IndSpec_famAt SS (LENGTH c.fields) c.idx),
    consList (fs ++ ps) rho)
Proof
  rpt disch_tac >>
  `LENGTH (REVERSE ps ++ REVERSE fs) = LENGTH (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
    (simp[IndSpec_length_fieldCtx,IndSpec_nP_def] >> decide_tac) >>
  simp[piBodyV_instL,IndSpec_ctorType_def,piBodyV_mkPis,REVERSE_APPEND]
QED

(* Lean: Fragment.IndSpec.rec_rule_law  InstallIota.lean:827 *)
Theorem IndSpec_rec_rule_law:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !j c. oEL j SS.toIndBase.ctors = SOME c ==>
    RecRuleLaw L (IndSpec_M3 L SS M) SS.toIndBase.recName (IndSpec_recInfo SS)
      (IndSpec_nP SS) (IndSpec_nP SS + 1 + IndSpec_n SS) (IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS)
      <|ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhs SS c j; inst := NONE; k := IndSpec_isK SS|>
        (IndSpec_ctorInfo SS c)
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> disch_tac >>
  gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `SetLib L` by gvs[IndLib_def,UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  PURE_REWRITE_TAC [RecRuleLaw_def,IndSpec_recInfo_def,IndSpec_ctorInfo_def,
    ConstInfo_accfupds,RecRule_accfupds,combinTheory.K_THM] >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `IndLib L` (fn th => assume_tac th >>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [MATCH_MP TeleFitV_instL th])) >>
  `MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams =
   MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams`
    by metis_tac[IndSpec_block_valuation_eq] >>
  qpat_x_assum `MAP (Level_eval phi) usj = _` kall_tac >>
  qpat_x_assum `LENGTH xs = _` (qx_choosel_then [`ps`,`m'`,`mins`,`isv`] strip_assume_tac o MATCH_MP install_iota_split) >>
  qpat_x_assum `LENGTH ys = _` (qx_choosel_then [`qs`,`fs`] strip_assume_tac o MATCH_MP install_iota_split_ctor) >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >> qpat_x_assum `ys = _` SUBST_ALL_TAC >>
  `LENGTH (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE isv ++
     [appList L (IndSpec_M3 L SS M (c:CtorSpec).name (MAP (Level_eval phi) usj)) (REVERSE qs ++ REVERSE fs)]) =
   LENGTH (IndSpec_recCtx SS)` by (simp[IndSpec_length_recCtx] >> decide_tac) >>
  `FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho
    (IndSpec_recCtx SS)
    (appList L (IndSpec_M3 L SS M (c:CtorSpec).name (MAP (Level_eval phi) usj)) (REVERSE qs ++ REVERSE fs) ::
     (isv ++ mins ++ [m'] ++ ps))` by (
      qpat_x_assum `TeleFitV L _ _ rho (IndSpec_recType SS) _` mp_tac >>
      simp[IndSpec_recType_eq,Excl "APPEND_ASSOC",GSYM APPEND_ASSOC] >>
      simp[TeleFitV_mkPis,IndSpec_length_recCtx,REVERSE_APPEND,Excl "APPEND_ASSOC",GSYM APPEND_ASSOC]) >>
  `IndSpec_Reader L SS env M (Level_substVal phi (IndSpec_recLparams SS) us)
    (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us)` by (
    metis_tac[IndSpec_reader3,IndSpec_Reader2_def]) >>
  mp_tac (Q.INST [`isv` |-> `isv`, `t` |->
    `appList L (IndSpec_M3 L SS M (c:CtorSpec).name (MAP (Level_eval phi) usj)) (REVERSE qs ++ REVERSE fs)`,
    `m` |-> `m'`, `FF` |-> `IndSpec_Fam L SS M`, `M'` |-> `IndSpec_M3 L SS M`,
    `phi` |-> `Level_substVal phi (IndSpec_recLparams SS) us`,
    `phi'` |-> `Level_substVal phi (IndSpec_recLparams SS) us`]
    (Q.INST_TYPE [`:'a` |-> `:'V`] IndSpec_Reader_fits_recCtx_iff)) >>
  simp[] >> disch_then strip_assume_tac >>
  `CtxWD L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))
    (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)` by (
      irule install_iota_ctx >> simp[] >> qexistsl_tac [`env`,`lo`] >> simp[]) >>
  drule_all_then strip_assume_tac IndSpec_CtxWD_append' >>
  `FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams))
     (base L) SS.toIndBase.params qs /\
   IndSpec_FitsFields L SS M (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams)
     (IndSpec_Fam L SS M (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) qs) qs (c:CtorSpec).fields fs /\
   appList L (IndSpec_M3 L SS M (c:CtorSpec).name (MAP (Level_eval phi) usj)) (REVERSE qs ++ REVERSE fs) =
     IndSpec_ctorVal L SS (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) j fs` by (
       irule IndSpec_ctor_app >> simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `qs = ps` by (
    irule FitsVals_eq_of_cond >> simp[] >>
    qexistsl_tac [`SS.toIndBase.params`, `L`, `M`,
      `IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)`, `base L`] >>
    simp[] >> conj_tac >- (
      rpt strip_tac >>
      `MEM p (ZIP (REVERSE qs, REVERSE ps))` by (irule List_mem_zip_reverse >> simp[]) >>
      qpat_x_assum `!p. MEM p (ZIP (TAKE _ _, TAKE _ _)) ==> _` (qspec_then `p` mp_tac) >>
      simp[TAKE_APPEND1,TAKE_LENGTH_ID_rwt,Excl "APPEND_ASSOC",GSYM APPEND_ASSOC]) >>
    metis_tac[CtxWD_ty]) >>
  qpat_x_assum `qs = ps` SUBST_ALL_TAC >>
  `IndSpec_Reader L SS env M (Level_substVal phi SS.toIndBase.lparams usj)
    (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) (Level_substVal phi SS.toIndBase.lparams usj)` by (
      metis_tac[IndSpec_reader3,IndSpec_Reader2_def]) >>
  `!e. MEM e (c:CtorSpec).idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH (c:CtorSpec).fields) e` by
    (gvs[IndSpec_Scoped_def] >> metis_tac[]) >>
  qabbrev_tac `ls = MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams` >>
  qabbrev_tac `iv = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) (c:CtorSpec).idx` >>
  `REVERSE (MAP (interp L (IndSpec_M3 L SS M) (Level_substVal phi SS.toIndBase.lparams usj)
      (consList fs (consList ps rho))) (c:CtorSpec).idx) = iv` by (
    simp[Abbr`iv`] >>
    qpat_x_assum `MAP (Level_substVal phi SS.toIndBase.lparams usj) _ = ls` (SUBST1_TAC o SYM) >>
    irule IndSpec_Reader_idxVals_eq >> simp[] >>
    qexistsl_tac [`IndSpec_Fam L SS M`,`env`,`IndSpec_nP SS + LENGTH (c:CtorSpec).fields`] >> simp[]) >>
  `MAP (interp L (IndSpec_M3 L SS M) phi (consList (fs ++ ps) rho))
    (MAP (Expr_instL SS.toIndBase.lparams usj) (c:CtorSpec).idx) = REVERSE iv` by (
      simp[MAP_MAP_o,combinTheory.o_DEF,interp_instL,consList_append] >>
      pop_assum (mp_tac o Q.AP_TERM `REVERSE`) >> simp[ETA_AX] >> metis_tac[REVERSE_REVERSE]) >>
  `DROP (IndSpec_nP SS + 1 + IndSpec_n SS)
     (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE isv) = REVERSE isv` by
    (simp[DROP_APPEND2] >> simp[GSYM LENGTH_REVERSE]) >>
  `!p. MEM p (ZIP (REVERSE iv,REVERSE isv)) ==> FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by (
    qpat_x_assum `!BB rho' II lsI rps ridx. _` (qspecl_then
      [`Expr_instL SS.toIndBase.lparams usj (IndSpec_famAt SS (LENGTH (c:CtorSpec).fields) (c:CtorSpec).idx)`,
       `consList (fs ++ ps) rho`, `SS.toIndBase.name`,
       `MAP (Level_subst SS.toIndBase.lparams usj) (IndSpec_lvls SS)`,
       `MAP (Expr_instL SS.toIndBase.lparams usj) (Expr_varsAt (LENGTH (c:CtorSpec).fields) (IndSpec_nP SS))`,
       `MAP (Expr_instL SS.toIndBase.lparams usj) (c:CtorSpec).idx`] mp_tac) >>
    simp[install_iota_piBody,IndSpec_famAt_def,Expr_instL_mkAppN,Expr_instL_def,Expr_varsAt_def,LENGTH_COUNT_LIST] >>
    CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  qpat_x_assum `MAP (Level_substVal phi SS.toIndBase.lparams usj) _ = ls`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices iv` by (
    simp[Abbr`iv`] >>
    `WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ctorType SS c)` by
      (irule IndSpec_wd_ctorType >> simp[] >> metis_tac[]) >>
    `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho
      (IndSpec_ctorType SS c))` by (irule IndSpec_ty_ctorType >> simp[] >> metis_tac[]) >>
    `IndSpec_NestFit L SS M (Level_substVal phi (IndSpec_recLparams SS) us)` by simp[IndSpec_NestFit_of_plain] >>
    mp_tac (Q.INST [`FF` |-> `IndSpec_Fam L SS M`, `M'` |-> `IndSpec_M3 L SS M`,
      `phi` |-> `Level_substVal phi (IndSpec_recLparams SS) us`,
      `phi'` |-> `Level_substVal phi (IndSpec_recLparams SS) us`]
      (Q.INST_TYPE [`:'a` |-> `:'V`] IndSpec_Reader_idxFit_of_wd)) >>
    simp[] >> disch_then (qspec_then `fs` mp_tac o CONJUNCT2) >> simp[]) >>
  `LENGTH iv = LENGTH isv` by (
    simp[Abbr`iv`,IndSpec_idxVals_def] >> gvs[IndSpec_Scoped_def] >> metis_tac[]) >>
  `iv = isv` by (
    `CtxTy L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices` by
      (irule CtxWD_ty >> simp[envP_def] >> metis_tac[]) >>
    irule FitsVals_eq_of_cond >> simp[] >>
    qexistsl_tac [`SS.toIndBase.indices`, `L`, `M`, `IndSpec_psi SS ls`, `envP L ps`] >> simp[] >>
    rpt strip_tac >>
    `MEM p (ZIP (REVERSE iv,REVERSE isv))` by (irule List_mem_zip_reverse >> simp[]) >>
    metis_tac[]) >>
  qpat_x_assum `iv = isv` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `appList L _ _ = IndSpec_ctorVal L _ _ _ _` (fn th => REWRITE_TAC[th]) >>
  unabbrev_all_tac >>
  PURE_REWRITE_TAC [Q.SPECL [`IndSpec_n SS`, `IndSpec_nP SS`]
    (DECIDE ``!a b:num. a + (b + 1) = b + 1 + a``)] >>
  irule IndSpec_rec_rule_core >> simp[] >> qexistsl_tac [`env`, `lo`] >> simp[]
QED
