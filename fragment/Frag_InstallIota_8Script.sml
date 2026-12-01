Theory Frag_InstallIota_8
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
  Frag_InstallIota_6 Frag_InstallIota_7

Libs intLib

(* Lean: Fragment.IndSpec.isK_spec  InstallIota.lean:949 *)
Theorem IndSpec_isK_spec:
  !SS. IndSpec_isK SS ==> ?c. SS.toIndBase.ctors = [c] /\ c.fields = []
Proof
  rw[IndSpec_isK_def] >>
  Cases_on `SS.toIndBase.ctors` >> fs[] >>
  Cases_on `t` >> fs[NULL_EQ]
QED

(* Lean: Fragment.IndSpec.split_recSpine  InstallIota.lean:960 *)
Theorem IndSpec_split_recSpine:
  !SS (xs : 'V list). LENGTH xs = IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS ==>
    ?ps m' mins iss. xs = REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE iss /\
      LENGTH ps = IndSpec_nP SS /\ LENGTH mins = IndSpec_n SS /\ LENGTH iss = IndSpec_nI SS
Proof
  rpt strip_tac >>
  `IndSpec_nP SS < LENGTH xs` by intLib.ARITH_TAC >>
  `IndSpec_nP SS <= LENGTH xs` by intLib.ARITH_TAC >>
  qabbrev_tac `rest = DROP (IndSpec_nP SS + 1) xs` >>
  `LENGTH rest = IndSpec_n SS + IndSpec_nI SS`
    by (simp[Abbr`rest`, LENGTH_DROP] >> intLib.ARITH_TAC) >>
  `IndSpec_n SS <= LENGTH rest` by intLib.ARITH_TAC >>
  `DROP (IndSpec_nP SS) xs = EL (IndSpec_nP SS) xs :: rest`
    by (qunabbrev_tac `rest` >> irule DROP_EL_CONS >> asm_rewrite_tac[]) >>
  qexistsl_tac [`REVERSE (TAKE (IndSpec_nP SS) xs)`, `EL (IndSpec_nP SS) xs`,
    `REVERSE (TAKE (IndSpec_n SS) rest)`, `REVERSE (DROP (IndSpec_n SS) rest)`] >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND, TAKE_DROP] >>
  qpat_x_assum `DROP (IndSpec_nP SS) xs = _` (fn th => PURE_REWRITE_TAC [GSYM th, TAKE_DROP]) >> REFL_TAC
QED

Triviality ind_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Triviality rec_spine_fit:
  !(L : 'V lib) lo env SS M phi rho us ps m mins iss t.
    IndLib L /\ LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Ok lo SS env ==>
    LENGTH ps = IndSpec_nP SS ==> LENGTH mins = IndSpec_n SS ==>
    LENGTH iss = IndSpec_nI SS ==>
    TeleFitV L (IndSpec_M3 L SS M) phi rho
      (Expr_instL (IndSpec_recLparams SS) us (IndSpec_recType SS))
      (REVERSE ps ++ [m] ++ REVERSE mins ++ REVERSE iss ++ [t]) ==>
    let ph = Level_substVal phi (IndSpec_recLparams SS) us in
    let ls = MAP ph SS.toIndBase.lparams in
      FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps /\
      L.Mem m (interp L (IndSpec_M3 L SS M) ph (consList ps rho) (IndSpec_motiveTy SS)) /\
      FitsVals L (IndSpec_M3 L SS M) ph (cons m (consList ps rho)) (IndSpec_minorsCtx SS) mins /\
      L.Mem t (IndSpec_Fam L SS M ls ps iss)
Proof
  rpt gen_tac >> strip_tac >> rpt disch_tac >> simp[] >>
  `SetLib L` by metis_tac[ind_setlib] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `IndSpec_Reader2 L env SS M (Level_substVal phi (IndSpec_recLparams SS) us)
     (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us)`
    by metis_tac[IndSpec_reader3] >>
  fs[IndSpec_Reader2_def] >>
  `LENGTH (REVERSE ps ++ [m] ++ REVERSE mins ++ REVERSE iss ++ [t]) =
     LENGTH (IndSpec_recCtx SS)` by (simp[IndSpec_length_recCtx] >> intLib.ARITH_TAC) >>
  qpat_x_assum `TeleFitV L _ _ _ _ _` mp_tac >>
  simp[TeleFitV_instL, IndSpec_recType_eq, TeleFitV_mkPis, REVERSE_APPEND] >>
  disch_tac >>
  drule_all IndSpec_Reader_fits_recCtx_iff >>
  disch_then (qspecl_then [`t`, `rho`, `m`] mp_tac) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[] >>
  strip_tac >> asm_rewrite_tac[]
QED

Triviality rec_spine_take:
  !SS (ps : 'V list) m mins tail.
    LENGTH ps = IndSpec_nP SS ==> LENGTH mins = IndSpec_n SS ==>
    TAKE (IndSpec_n SS + (IndSpec_nP SS + 1))
      (REVERSE ps ++ [m] ++ REVERSE mins ++ tail) = REVERSE ps ++ [m] ++ REVERSE mins
Proof
  rpt strip_tac >>
  `IndSpec_n SS + (IndSpec_nP SS + 1) = LENGTH (REVERSE ps ++ [m] ++ REVERSE mins)`
    by simp[] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  PURE_ONCE_REWRITE_TAC [TAKE_APPEND] >>
  simp[TAKE_LENGTH_ID]
QED

Triviality rec_spine_take_snoc:
  !SS (ps : 'V list) m mins tail t.
    LENGTH ps = IndSpec_nP SS ==> LENGTH mins = IndSpec_n SS ==>
    TAKE (IndSpec_n SS + (IndSpec_nP SS + 1))
      (REVERSE ps ++ [m] ++ REVERSE mins ++ tail ++ [t]) = REVERSE ps ++ [m] ++ REVERSE mins
Proof
  rpt strip_tac >>
  qspecl_then [`SS`, `ps`, `m`, `mins`, `tail ++ [t]`] mp_tac rec_spine_take >> simp[]
QED

Triviality rec_fam_inst:
  !(L : 'V lib) lo env SS M phi ps iss t.
    IndLib L /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
    EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    LENGTH ps = IndSpec_nP SS ==>
    let ls = MAP phi SS.toIndBase.lparams in
    FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
    L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
    IndSpec_Inst L SS M ls (IndSpec_Fam L SS M ls ps) ps iss t
Proof
  rpt gen_tac >> strip_tac >> simp[] >> rpt disch_tac >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDep] >>
  `IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps`
    by metis_tac[IndSpec_domsBounded_of] >>
  `IndSpec_ContOk L SS M (MAP phi SS.toIndBase.lparams) ps`
    by metis_tac[IndSpec_contOk_of_plain] >>
  qpat_x_assum `L.Mem t _` mp_tac >> simp[IndSpec_mem_Fam]
QED

Triviality nonempty_snoc:
  !(vs : 'V list). vs <> [] ==> ?xs t. vs = xs ++ [t]
Proof
  Cases using SNOC_CASES >> simp[SNOC_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.rec_rule_lawK  InstallIota.lean:986 *)
Theorem IndSpec_rec_rule_lawK:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !c. SS.toIndBase.ctors = [c] ==> c.fields = [] ==>
    RecRuleLawK L (IndSpec_M3 L SS M) SS.toIndBase.recName (IndSpec_recInfo SS)
      (IndSpec_nP SS + 1 + IndSpec_n SS) (IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS)
      <|ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhs SS c 0; inst := NONE; k := IndSpec_isK SS|>
Proof
  rpt strip_tac >>
  fs[RecRuleLawK_def, IndSpec_recInfo_def] >> rpt gen_tac >> rpt disch_tac >>
  `vs <> []` by (strip_tac >> fs[]) >>
  drule nonempty_snoc >> strip_tac >> qpat_x_assum `vs = _` SUBST_ALL_TAC >>
  `LENGTH xs = IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS` by fs[] >>
  drule IndSpec_split_recSpine >> strip_tac >> qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  qspecl_then [`L`, `lo`, `env`, `SS`, `M`, `phi`, `rho`, `us`, `ps`, `m'`, `mins`, `iss`, `t`]
    mp_tac rec_spine_fit >> simp[] >> strip_tac >>
  `IndSpec_Inst L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
     (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps iss t`
    by (qspecl_then [`L`, `lo`, `env`, `SS`, `M`,
          `Level_substVal phi (IndSpec_recLparams SS) us`, `ps`, `iss`, `t`]
          mp_tac rec_fam_inst >> simp[]) >>
  qpat_x_assum `IndSpec_Inst L SS M _ _ _ _ _` (mp_tac o REWRITE_RULE [IndSpec_Inst_def]) >>
  disch_then (qx_choose_then `j` (qx_choose_then `cc` (qx_choose_then `fs` strip_assume_tac))) >>
  `j = 0 /\ cc = c` by (qpat_x_assum `oEL j _ = _` mp_tac >> Cases_on `j` >> simp[oEL_def]) >>
  gvs[] >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `fs = []` by metis_tac[LENGTH_NIL] >> qpat_x_assum `fs = []` SUBST_ALL_TAC >>
  `DROP (IndSpec_nP SS) (REVERSE ps) = []` by metis_tac[DROP_LENGTH_NIL, LENGTH_REVERSE] >>
  qspecl_then [`L`, `lo`, `env`, `SS`] mp_tac IndSpec_rec_rule_core >>
  simp[] >> disch_then (qspec_then `M` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`phi`, `rho`, `us`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`0`, `c`] mp_tac) >>
  simp[oEL_def] >> disch_then (qspecl_then [`ps`, `mins`, `m'`] mp_tac) >>
  simp[rec_spine_take, rec_spine_take_snoc]
QED

(* Lean: Fragment.IndSpec.rec_rule_slot  InstallIota.lean:1051 *)
Theorem IndSpec_rec_rule_slot:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !j c. oEL j SS.toIndBase.ctors = SOME c ==>
    RecRuleSlotLaw L (IndSpec_M3 L SS M) SS.toIndBase.recName (IndSpec_recInfo SS)
      (IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS)
      <|ctor := c.name; nfields := LENGTH c.fields; rhs := IndSpec_ruleRhs SS c j; inst := NONE; k := IndSpec_isK SS|>
        (IndSpec_ctorInfo SS c)
Proof
  rpt strip_tac >> fs[RecRuleSlotLaw_def, IndSpec_recInfo_def, IndSpec_ctorInfo_def] >>
  rpt strip_tac >>
  `LENGTH xs = IndSpec_nP SS + 1 + IndSpec_n SS + IndSpec_nI SS` by fs[] >>
  drule IndSpec_split_recSpine >> strip_tac >> qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  qspecl_then [`L`, `lo`, `env`, `SS`, `M`, `phi`, `rho`, `us`, `ps`, `m'`, `mins`, `iss`, `L.pt`]
    mp_tac rec_spine_fit >> simp[] >> strip_tac >>
  `IndSpec_Inst L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
     (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps iss L.pt`
    by (qspecl_then [`L`, `lo`, `env`, `SS`, `M`,
          `Level_substVal phi (IndSpec_recLparams SS) us`, `ps`, `iss`, `L.pt`]
          mp_tac rec_fam_inst >> simp[]) >>
  `IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)` by
    (qpat_x_assum `IndSpec_Inst L SS M _ _ _ _ _` mp_tac >>
     simp[IndSpec_Inst_def, IndSpec_ctorVal_def] >>
     metis_tac[IndLib_def]) >>
  `IndSpec_Reader2 L env SS M (Level_substVal phi (IndSpec_recLparams SS) us)
     (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us)`
    by metis_tac[IndSpec_reader3] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `MAP (Level_eval phi) usj = MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams`
    by metis_tac[IndSpec_block_valuation_eq, IndSpec_lparams_map_substVal] >>
  DISJ2_TAC >>
  fs[IndSpec_Reader2_def] >>
  `IndSpec_M3 L SS M c.name (MAP (Level_eval phi) usj) =
     IndSpec_ctorSet L SS M (MAP (Level_eval phi) usj) j c` by metis_tac[] >>
  `IndSpec_ctorSet L SS M (MAP (Level_eval phi) usj) j c = L.pt` by
    (simp[IndSpec_ctorSet_def] >> irule lamCtx_eq_pt >>
     simp[IndSpec_ctorVal_def] >> metis_tac[ind_setlib]) >>
  metis_tac[appList_pt]
QED
