Theory Frag_IotaRead_3
Libs intLib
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
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_IotaRead_1 Frag_IotaRead_2

Theorem rule_lookup_local:
  oEL i (IndSpec_rules SS) = SOME rl ==>
  i < IndSpec_n SS /\
  ?c. oEL i SS.toIndBase.ctors = SOME c /\
    MEM c SS.toIndBase.ctors /\
    List_getD SS.toIndBase.ctors i <|name := ""; fields := []; idx := []|> = c /\
    rl = <|ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhs SS c i;
           inst := NONE; k := IndSpec_isK SS|>
Proof
  simp[IndSpec_rules_def, oEL_EQ_EL, LENGTH_COUNT_LIST, IndSpec_n_def] >>
  strip_tac >>
  fs[EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, List_getD_def, oEL_THM, Option_getD_def] >>
  metis_tac[MEM_EL]
QED

Theorem rule_split_local:
  LENGTH xs = p + 1 + n ==>
  ?ps m mins. xs = REVERSE ps ++ [m] ++ REVERSE mins /\
    LENGTH ps = p /\ LENGTH mins = n
Proof
  strip_tac >>
  `p <= LENGTH xs` by intLib.ARITH_TAC >>
  Cases_on `DROP p xs` >-
    (qsuff_tac `F` >- simp[] >>
     qpat_x_assum `DROP p xs = []` (mp_tac o AP_TERM ``LENGTH``) >>
     REWRITE_TAC [LENGTH_DROP, LENGTH] >> intLib.ARITH_TAC) >>
  `LENGTH t = n` by
    (qpat_x_assum `DROP p xs = h::t` (mp_tac o AP_TERM ``LENGTH``) >>
     REWRITE_TAC [LENGTH_DROP, LENGTH] >> intLib.ARITH_TAC) >>
  qexistsl_tac [`REVERSE (TAKE p xs)`, `h`, `REVERSE t`] >>
  conj_tac >- (REWRITE_TAC [REVERSE_REVERSE, GSYM APPEND_ASSOC, APPEND] >>
    qpat_x_assum `DROP p xs = h::t` (fn h =>
      ACCEPT_TAC (SYM (REWRITE_RULE [h] (Q.SPECL [`p`, `xs`] TAKE_DROP))))) >>
  asm_simp_tac bool_ss [LENGTH_REVERSE, LENGTH_TAKE_EQ]
QED

Theorem rule_take_local:
  !as' bs' j. TAKE (LENGTH as' + j) (as' ++ bs') = as' ++ TAKE j bs'
Proof
  Induct >> ASM_REWRITE_TAC [LENGTH, APPEND, ADD_CLAUSES, TAKE_def, DECIDE ``SUC n <> 0``, SUC_SUB1]
QED

(* Lean: Fragment.IndSpec.rule_holds  IotaRead.lean:252 *)
Theorem IndSpec_rule_holds:
  !(L : 'V lib) lo env SS. IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !vals. LENGTH vals = LENGTH (IndSpec_recLparams SS) ==>
    !i rl. oEL i (IndSpec_rules SS) = SOME rl ==>
      RuleHolds L (IndSpec_M3 L SS M) (valOf (IndSpec_recLparams SS) vals)
        (IndSpec_M3 L SS M SS.toIndBase.recName vals) (IndSpec_recType SS)
        (IndSpec_nP SS + 1 + IndSpec_n SS) i rl
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> disch_tac >>
  gen_tac >> disch_tac >> disch_tac >> gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  (* Read the selected constructor and minor position. *)
  drule rule_lookup_local >> strip_tac >> qpat_x_assum `rl = _` SUBST_ALL_TAC >>
  REWRITE_TAC [RuleHolds_def, IndSpec_motivePos_recType, SOME_11] >>
  ntac 2 gen_tac >> disch_then (SUBST1_TAC o SYM) >>
  asm_simp_tac bool_ss [IndSpec_minorsOf_recType, oEL_EQ_EL, EL_MAP, EL_COUNT_LIST,
    LENGTH_COUNT_LIST, LENGTH_MAP, SOME_11, RecRule_accfupds, K_THM] >>
  disch_then SUBST1_TAC >>
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qabbrev_tac `phi = valOf (IndSpec_recLparams SS) vals` >>
  drule rule_split_local >> strip_tac >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  rename1 `LENGTH (REVERSE ps ++ [m'] ++ REVERSE mins) = _` >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_Reader2 L env SS M phi (IndSpec_M3 L SS M) phi` by
    metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phi` by
    fs[IndSpec_Reader2_def] >>
  (* Split the fitted recursor prefix into parameters, motive, and minors. *)
  `IndSpec_recCtx SS = (IndSpec_famVars SS (IndSpec_n SS + 1) ::
     IndSpec_indicesAt SS (IndSpec_n SS + 1)) ++
     (IndSpec_minorsCtx SS ++ [IndSpec_motiveTy SS] ++ SS.toIndBase.params)` by
    simp[IndSpec_recCtx_def, APPEND_ASSOC] >>
  qpat_x_assum `TeleFitV _ _ _ _ (IndSpec_recType SS) _` mp_tac >>
  REWRITE_TAC [IndSpec_recType_eq] >>
  qpat_x_assum `IndSpec_recCtx SS = _` (fn h => ONCE_REWRITE_TAC [h]) >>
  ONCE_REWRITE_TAC [Expr_mkPis_append] >>
  `LENGTH (REVERSE ps ++ [m'] ++ REVERSE mins) =
     LENGTH (IndSpec_minorsCtx SS ++ [IndSpec_motiveTy SS] ++ SS.toIndBase.params)` by
    simp[IndSpec_length_minorsCtx, GSYM IndSpec_nP_def] >>
  asm_simp_tac bool_ss [TeleFitV_mkPis] >>
  `REVERSE (REVERSE ps ++ [m'] ++ REVERSE mins) = mins ++ ([m'] ++ ps)` by
    simp[REVERSE_APPEND, APPEND_ASSOC] >>
  `LENGTH mins = LENGTH (IndSpec_minorsCtx SS)` by simp[IndSpec_length_minorsCtx] >>
  qpat_x_assum `REVERSE (REVERSE ps ++ [m'] ++ REVERSE mins) = _`
    (fn h => ONCE_REWRITE_TAC [h]) >>
  REWRITE_TAC [GSYM APPEND_ASSOC] >>
  asm_simp_tac bool_ss [FitsVals_append, APPEND, FitsVals_def, consList_def] >>
  strip_tac >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps` by
    (mp_tac (Q.INST [`rho` |-> `base L`, `ps` |-> `ps`, `FF` |-> `IndSpec_Fam L SS M`,
                    `M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phi`] (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader_fits_params)) >>
     simp[]) >>
  (* The minor domain is read after the preceding minors. *)
  qabbrev_tac `minsE = REVERSE (TAKE i (REVERSE mins))` >>
  `LENGTH minsE = i` by (simp[Abbr `minsE`, LENGTH_TAKE_EQ] >> intLib.ARITH_TAC) >>
  `TAKE (IndSpec_nP SS + 1 + i) (REVERSE ps ++ [m'] ++ REVERSE mins) =
     REVERSE (minsE ++ [m'] ++ ps)` by
    (`IndSpec_nP SS + 1 + i = LENGTH (REVERSE ps ++ [m']) + i` by simp[] >>
     pop_assum (fn h => ONCE_REWRITE_TAC [h]) >>
     simp[APPEND_ASSOC, rule_take_local, REVERSE_APPEND, Abbr `minsE`]) >>
  `oEL (IndSpec_nP SS + 1 + i) (REVERSE (IndSpec_recCtx SS)) =
     SOME (IndSpec_minorTy SS c i)` by simp[IndSpec_recCtx_reverse_minor] >>
  drule Expr_piBodyV_mkPis_at >>
  disch_then (qspecl_then
    [`Expr_mkAppN (Expr_bvar (1 + IndSpec_nI SS + IndSpec_n SS))
       (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0])`,
     `REVERSE (minsE ++ [m'] ++ ps)`] mp_tac) >>
  simp[] >> disch_then (qspec_then `base L` strip_assume_tac) >>
  qpat_x_assum `piBodyV _ (IndSpec_recType SS) _ = _` mp_tac >>
  simp[IndSpec_recType_eq] >> strip_tac >>
  qpat_x_assum `_ = D` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = rhoq` (SUBST_ALL_TAC o SYM) >>
  `LENGTH (minsE ++ [m']) = i + 1` by simp[] >>
  (* Remove the lift over the motive and preceding minors to fit the fields. *)
  `LENGTH ys = LENGTH (IndSpec_fieldCtxAt SS c (i + 1))` by
    simp[IndSpec_length_fieldCtxAt] >>
  `consList (minsE ++ [m'] ++ ps) (base L) =
     consList (minsE ++ [m']) (consList ps (base L))` by
    simp[APPEND_ASSOC, consList_append] >>
  qabbrev_tac `fs = REVERSE ys` >>
  `LENGTH fs = LENGTH c.fields` by simp[Abbr `fs`] >>
  `FitsVals L (IndSpec_M3 L SS M) phi (consList ps (base L))
     (IndSpec_fieldCtx SS c.fields) fs` by
    (`TeleFitV L (IndSpec_M3 L SS M) phi (consList (minsE ++ [m'] ++ ps) (base L))
        (IndSpec_minorTy SS c i) (ys ++ [])` by
       (REWRITE_TAC [listTheory.APPEND_NIL] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `TeleFitV _ _ _ _ _ (ys ++ [])` mp_tac >>
     REWRITE_TAC [IndSpec_minorTy_shape] >>
     asm_simp_tac bool_ss [TeleFitV_mkPis_append,
          IndSpec_fieldCtxAt_def, FitsVals_liftCtx_liftN, Abbr `fs`]) >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of_plain] >>
  `WellDenoted L (IndSpec_M3 L SS M) phi (base L) (IndSpec_ctorType SS c)` by
    metis_tac[IndSpec_wd_ctorType] >>
  `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi (base L) (IndSpec_ctorType SS c))` by
    metis_tac[IndSpec_ty_ctorType] >>
  `CtxWD L (IndSpec_M3 L SS M) phi (consList ps (base L))
     (IndSpec_fieldCtx SS c.fields)` by
    (mp_tac (Q.INST [`rho` |-> `base L`, `ps` |-> `ps`, `FF` |-> `IndSpec_Fam L SS M`,
                     `M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phi`] (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader_idxFit_of_wd)) >>
     simp[]) >>
  `!k f. oEL k c.fields = SOME f ==>
     IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - k) f` by
    fs[IndSpec_Scoped_def, SF SFY_ss] >>
  mp_tac (Q.INST [`rho` |-> `base L`, `ps` |-> `ps`, `FF` |-> `IndSpec_Fam L SS M`,
                  `M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phi`, `fields` |-> `c.fields`,
                  `vs` |-> `fs`] (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader_fits_fieldCtx)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
    (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs` by
    metis_tac[] >>
  `!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==>
    k < LENGTH c.fields ==> IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f` by
    metis_tac[] >>
  (* Read the indices and constructor value from the minor conclusion. *)
  qpat_x_assum `OPTION_MAP _ (piBodyV _ _ ys) = _` mp_tac >>
  asm_simp_tac bool_ss [IndSpec_minorTy_shape, piBodyV_mkPis, conclV_mkPis,
    conclV_mkAppN_bvar, IndSpec_length_ihCtx, OPTION_MAP_DEF, FST, SND, SOME_11, PAIR_EQ] >>
  strip_tac >>
  qpat_x_assum `_ = CC` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = rhoc` (SUBST_ALL_TAC o SYM) >>
  asm_simp_tac bool_ss [Expr_args_mkAppN, Expr_args_def, APPEND] >>
  mp_tac (Q.INST [`j` |-> `i`, `M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phi`,
                   `rho` |-> `base L`, `nIh` |-> `LENGTH (CtorSpec_recFields c)`,
                   `oo` |-> `i + 1`, `ihsE` |-> `REPLICATE (LENGTH (CtorSpec_recFields c)) L.pt`,
                   `os` |-> `minsE ++ [m']`, `ps` |-> `ps`] (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader2_read_concl_args)) >>
  asm_simp_tac bool_ss [LENGTH_REPLICATE] >>
  disch_then (fn h => REWRITE_TAC [ADD_ASSOC, REWRITE_RULE [ADD_ASSOC] h]) >>
  (* Instantiate the core iota equation at the supplied level values. *)
  `Level_substVal phi (IndSpec_recLparams SS) (MAP Level_ofNat vals) = phi` by
    simp[Abbr `phi`, Level_substVal_ofNat] >>
  mp_tac (Q.SPECL [`L`, `lo`, `env`, `SS`] IndSpec_rec_rule_core) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `M` mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [`phi`, `base L`, `MAP Level_ofNat vals`] mp_tac) >>
  asm_simp_tac bool_ss [LENGTH_MAP] >>
  disch_then (qspecl_then [`i`, `c`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [`ps`, `mins`, `fs`, `m'`] mp_tac) >>
  asm_simp_tac bool_ss [Level_map_eval_ofNat, interp_instL, IndSpec_length_minorsCtx] >>
  `LENGTH (REVERSE ps) = IndSpec_nP SS` by simp[] >>
  qpat_x_assum `LENGTH (REVERSE ps ++ [m'] ++ REVERSE mins) = IndSpec_nP SS + 1 + IndSpec_n SS` (fn h =>
    qpat_x_assum `LENGTH (REVERSE ps) = _` (fn hp =>
    simp_tac bool_ss [GSYM h, GSYM hp, TAKE_APPEND1, TAKE_LENGTH_ID, DROP_APPEND1,
                          DROP_LENGTH_NIL, APPEND, LESS_EQ_REFL])) >>
  REWRITE_TAC [GSYM APPEND_ASSOC, listTheory.APPEND] >>
  simp[Abbr `fs`]
QED
