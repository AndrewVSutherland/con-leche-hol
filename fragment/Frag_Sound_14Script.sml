Theory Frag_Sound_14
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13

fun model_spec th k =
  qpat_assum `SetLib L` (fn h =>
  qpat_assum `EnvModel L env M` (fn hm =>
    k (MATCH_MP (Q.SPECL [`env`, `M`] (MATCH_MP (Q.SPEC `L` th) h)) hm)))

fun env_field n k = qpat_assum `EnvModel L env M`
  (k o el n o CONJUNCTS o REWRITE_RULE [EnvModel_def])

fun nested_law_tac major =
  gen_tac >> ntac 3 disch_tac >>
  qpat_assum `RecRuleLawN L M c ci nPc _ _ rl cij`
    (qspecl_then [`phi`, `rho`, `us`, `usj`,
      `MAP (interp L M phi rho) (TAKE ^major args)`,
      `MAP (interp L M phi rho) margs`] mp_tac o
      REWRITE_RULE [RecRuleLawN_def]) >> simp[]

(* Lean: Fragment.Red.iotaK_sound  Sound.lean:2010 *)
Theorem Red_iotaK_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci numParams numMotives numMinors numIndices rules args rl.
  Env_findQ env c = SOME ci ==>
  ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = (((numParams + numMotives) + numMinors) + numIndices) + 1 ==>
  Expr_hasPis ci.type ((((numParams + numMotives) + numMinors) + numIndices) + 1) ==>
  MEM rl rules ==>
  rl.k ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    ((numParams + numMotives) + numMinors) args))
Proof
  rpt strip_tac >>
  model_spec Red_iotaK_core_sem
    (qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `rl`,
      `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`] (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))) >>
  asm_rewrite_tac[] >>
  env_field 7 (qspecl_then [`c`, `ci`, `numParams`, `numMotives`, `numMinors`,
    `numIndices`, `rules`] mp_tac) >> asm_rewrite_tac[] >> metis_tac[]
QED

(* Lean: Fragment.Red.iotaNestedStrict_sound  Sound.lean:2027 *)
Theorem Red_iotaNestedStrict_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij I' nPc nfj margs rl lvs pinst
    dM bM I0 ls0 dargs ci0 nP0 nI0 cs0 S0 numBefore majorIdx residual II lsI rps ridx.
  numBefore = (numParams + numMotives) + numMinors ==>
  majorIdx = ((numParams + numMotives) + numMinors) + numIndices ==>
  Env_findQ env c = SOME ci ==>
  ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  RedSem L env M phi Gamma (List_getD args majorIdx (Expr_bvar 0)) major ==>
  major = Expr_mkAppN (Expr_const cj usj) margs ==>
  MEM rl rules ==>
  rl.ctor = cj ==>
  rl.inst = SOME (lvs, pinst) ==>
  Env_findQ env cj = SOME cij ==>
  cij.kind = ConstKind_ctor I' nPc nfj ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = nPc + rl.nfields ==>
  Expr_hasPis cij.type (nPc + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  dM = Expr_mkAppN (Expr_const I0 ls0) dargs ==>
  Env_findQ env I0 = SOME ci0 ==>
  ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 ==>
  LENGTH ls0 = LENGTH ci0.lparams ==>
  LENGTH dargs = nP0 + nI0 ==>
  Expr_hasPis ci0.type (nP0 + nI0) ==>
  lo.le (Level_succ Level_zero) (Level_subst ci0.lparams ls0 S0.toIndBase.sort) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = nPc ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP nPc margs))
Proof
  rpt strip_tac >>
  qpat_x_assum `numBefore = _` SUBST_ALL_TAC >>
  qpat_x_assum `majorIdx = _` SUBST_ALL_TAC >>
  qpat_x_assum `rl.ctor = cj` (SUBST_ALL_TAC o SYM) >>
  `RecRuleLawN L M c ci nPc (numParams + numMotives + numMinors)
      (numParams + numMotives + numMinors + numIndices) rl cij` by
    (env_field 4 (qspecl_then [`c`, `ci`, `numParams`, `numMotives`, `numMinors`,
      `numIndices`, `rules`] mp_tac) >> simp[] >> metis_tac[]) >>
  `Expr_hasPis cij.type (LENGTH margs)` by metis_tac[] >>
  model_spec Red_iota_core_strict
    (qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`, `rl.ctor`,
      `usj`, `cij`, `margs`, `Expr_instL ci.lparams us rl.rhs`, `dM`, `bM`,
      `nPc`, `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`]
      (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))) >>
  asm_rewrite_tac[arithmeticTheory.LESS_EQ_ADD] >> rpt conj_tac
  >- (model_spec Red_strict_dom (fn th =>
        qpat_assum `LevelOracle lo` (fn hlo =>
          qspecl_then [`Gamma`, `c`, `us`, `ci`, `args`, `numParams + numMotives + numMinors + numIndices`, `dM`, `bM`,
            `I0`, `ls0`, `dargs`, `ci0`, `nP0`, `nI0`, `cs0`, `S0`] mp_tac
            (MATCH_MP (Q.SPECL [`phi`, `lo`] th) hlo))) >> asm_rewrite_tac[])
  >> nested_law_tac ``numParams + numMotives + numMinors + numIndices``
QED

(* Lean: Fragment.Red.iotaNested_sound  Sound.lean:2074 *)
Theorem Red_iotaNested_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij I' nPc nfj margs rl lvs pinst
    dM bM tM doms' tys' numBefore majorIdx residual II lsI rps ridx.
  numBefore = (numParams + numMotives) + numMinors ==>
  majorIdx = ((numParams + numMotives) + numMinors) + numIndices ==>
  Env_findQ env c = SOME ci ==>
  ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  RedSem L env M phi Gamma (List_getD args majorIdx (Expr_bvar 0)) major ==>
  major = Expr_mkAppN (Expr_const cj usj) margs ==>
  MEM rl rules ==>
  rl.ctor = cj ==>
  rl.inst = SOME (lvs, pinst) ==>
  Env_findQ env cj = SOME cij ==>
  cij.kind = ConstKind_ctor I' nPc nfj ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = nPc + rl.nfields ==>
  Expr_hasPis cij.type (nPc + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  InferSem L env M phi Gamma major tM ==>
  DefEqSem L env M phi Gamma tM dM ==>
  Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' ==>
  LENGTH tys' = LENGTH doms' ==>
  (!p.
    MEM p (ZIP (margs, tys')) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys', doms')) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = nPc ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP nPc margs))
Proof
  rpt strip_tac >>
  qpat_x_assum `numBefore = _` SUBST_ALL_TAC >>
  qpat_x_assum `majorIdx = _` SUBST_ALL_TAC >>
  qpat_x_assum `rl.ctor = cj` (SUBST_ALL_TAC o SYM) >>
  `RecRuleLawN L M c ci nPc (numParams + numMotives + numMinors)
      (numParams + numMotives + numMinors + numIndices) rl cij` by
    (env_field 4 (qspecl_then [`c`, `ci`, `numParams`, `numMotives`, `numMinors`,
      `numIndices`, `rules`] mp_tac) >> simp[] >> metis_tac[]) >>
  `Expr_hasPis cij.type (LENGTH margs)` by metis_tac[] >>
  model_spec Red_iota_core
    (qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`, `rl.ctor`,
      `usj`, `cij`, `margs`, `Expr_instL ci.lparams us rl.rhs`, `dM`, `bM`,
      `tM`, `doms'`, `tys'`, `nPc`, `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`]
      (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))) >>
  asm_rewrite_tac[arithmeticTheory.LESS_EQ_ADD] >> rpt conj_tac
  >> nested_law_tac ``numParams + numMotives + numMinors + numIndices``
QED

(* Lean: Fragment.Red.iotaNestedSlot_sound  Sound.lean:2119 *)
Theorem Red_iotaNestedSlot_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij I' nPc nfj margs rl lvs pinst
    dM bM doms' tys' numBefore majorIdx residual II lsI rps ridx.
  numBefore = (numParams + numMotives) + numMinors ==>
  majorIdx = ((numParams + numMotives) + numMinors) + numIndices ==>
  Env_findQ env c = SOME ci ==>
  ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  RedSem L env M phi Gamma (List_getD args majorIdx (Expr_bvar 0)) major ==>
  major = Expr_mkAppN (Expr_const cj usj) margs ==>
  MEM rl rules ==>
  rl.ctor = cj ==>
  rl.inst = SOME (lvs, pinst) ==>
  Env_findQ env cj = SOME cij ==>
  cij.kind = ConstKind_ctor I' nPc nfj ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = nPc + rl.nfields ==>
  Expr_hasPis cij.type (nPc + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' ==>
  LENGTH tys' = LENGTH doms' ==>
  (!p.
    MEM p (ZIP (margs, tys')) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys', doms')) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = nPc ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP nPc margs))
Proof
  rpt strip_tac >>
  qpat_x_assum `numBefore = _` SUBST_ALL_TAC >>
  qpat_x_assum `majorIdx = _` SUBST_ALL_TAC >>
  qpat_x_assum `rl.ctor = cj` (SUBST_ALL_TAC o SYM) >>
  `RecRuleLawN L M c ci nPc (numParams + numMotives + numMinors)
      (numParams + numMotives + numMinors + numIndices) rl cij` by
    (env_field 4 (qspecl_then [`c`, `ci`, `numParams`, `numMotives`, `numMinors`,
      `numIndices`, `rules`] mp_tac) >> simp[] >> metis_tac[]) >>
  `Expr_hasPis cij.type (LENGTH margs)` by metis_tac[] >>
  model_spec Red_iota_core_slot
    (qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`, `rl.ctor`,
      `usj`, `cij`, `margs`, `Expr_instL ci.lparams us rl.rhs`, `dM`, `bM`,
      `doms'`, `tys'`, `nPc`, `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`]
      (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))) >>
  asm_rewrite_tac[arithmeticTheory.LESS_EQ_ADD] >> rpt conj_tac
  >- (`RecRuleSlotLaw L M c ci (numParams + numMotives + numMinors + numIndices) rl cij` by
        (env_field 6 (qspecl_then [`c`, `ci`, `numParams`, `numMotives`, `numMinors`,
          `numIndices`, `rules`] mp_tac) >> simp[] >> metis_tac[]) >>
      model_spec Red_slot_of_law
        (qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `numParams + numMotives + numMinors + numIndices`,
          `dM`, `rl`, `usj`, `cij`, `margs`] mp_tac) >> simp[])
  >> nested_law_tac ``numParams + numMotives + numMinors + numIndices``
QED

fun solve_model_case th args =
  model_spec th
    (qspecl_then args (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))) >>
  asm_rewrite_tac[]

fun solve_oracle_case th args =
  model_spec th (fn th' =>
    qpat_assum `LevelOracle lo` (fn hlo =>
      qspecl_then args (match_mp_tac o CONV_RULE (REPEATC (REWR_CONV AND_IMP_INTRO)))
        (MATCH_MP (Q.SPECL [`phi`, `lo`] th') hlo))) >>
  asm_rewrite_tac[]

Theorem fragment_mutual_sound[local]:
  SetLib L /\ EnvModel L env M /\ LevelOracle lo ==>
  (!Gamma e e'. Red lo env Gamma e e' ==> RedSem L env M phi Gamma e e') /\
  (!Gamma a b. DefEq lo env Gamma a b ==> DefEqSem L env M phi Gamma a b) /\
  (!Gamma a b. DefEqLams lo env Gamma a b ==> LamsSem L env M phi Gamma a b) /\
  (!Gamma TT a b. DefEqIn lo env Gamma TT a b ==> DefEqInSem L env M phi Gamma TT a b) /\
  (!Gamma e TT. Infer lo env Gamma e TT ==> InferSem L env M phi Gamma e TT)
Proof
  strip_tac >>
  qspecl_then [`lo`, `env`, `RedSem L env M phi`, `DefEqSem L env M phi`,
    `LamsSem L env M phi`, `DefEqInSem L env M phi`, `InferSem L env M phi`]
    (match_mp_tac o BETA_RULE) Red_ind >>
  rpt conj_tac >> rpt strip_tac
  >- (irule Red_refl_sound >> simp[] >> metis_tac[])
  >- (irule Red_trans_sound >> simp[] >> metis_tac[])
  >- (irule Red_appFn_sound >> simp[] >> metis_tac[])
  >- (irule Red_beta_sound >> simp[] >> metis_tac[])
  >- (irule Red_zeta_sound >> simp[] >> metis_tac[])
  >- (irule Red_delta_sound >> simp[] >> metis_tac[])
  >- (solve_oracle_case Red_iota_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `margs`, `rl`, `dM`, `bM`, `tM`, `doms'`, `tys'`,
       `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`,
       `residual`, `II`, `lsI`, `rps`, `ridx`])
  >- (solve_oracle_case Red_iotaProp_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `margs`, `rl`, `dM`, `bM`, `doms'`, `tys'`,
       `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`,
       `residual`, `II`, `lsI`, `rps`, `ridx`, `Ii`, `u`])
  >- (solve_oracle_case Red_iotaNested_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `I'`, `nPc`, `nfj`, `margs`, `rl`, `lvs`, `pinst`,
       `dM`, `bM`, `tM`, `doms'`, `tys'`, `numParams + numMotives + numMinors`, `numParams +
       numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`])
  >- (solve_oracle_case Red_iotaSlot_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `margs`, `rl`, `dM`, `bM`, `doms'`, `tys'`,
       `numParams + numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`,
       `residual`, `II`, `lsI`, `rps`, `ridx`])
  >- (solve_oracle_case Red_iotaNestedSlot_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `I'`, `nPc`, `nfj`, `margs`, `rl`, `lvs`, `pinst`,
       `dM`, `bM`, `doms'`, `tys'`, `numParams + numMotives + numMinors`, `numParams +
       numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`])
  >- (solve_oracle_case Red_iotaStrict_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `margs`, `rl`, `dM`, `bM`, `I0`, `ls0`, `dargs`,
       `ci0`, `nP0`, `nI0`, `cs0`, `S0`, `numParams + numMotives + numMinors`, `numParams +
       numMotives + numMinors + numIndices`, `residual`, `II`, `lsI`, `rps`, `ridx`])
  >- (solve_oracle_case Red_iotaNestedStrict_sound
      [`Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`, `rules`,
       `args`, `major`, `cj`, `usj`, `cij`, `I'`, `nPc`, `nfj`, `margs`, `rl`, `lvs`, `pinst`,
       `dM`, `bM`, `I0`, `ls0`, `dargs`, `ci0`, `nP0`, `nI0`, `cs0`, `S0`, `numParams +
       numMotives + numMinors`, `numParams + numMotives + numMinors + numIndices`, `residual`,
       `II`, `lsI`, `rps`, `ridx`])
  >- (solve_model_case Red_iotaK_sound
      [`phi`, `Gamma`, `c`, `us`, `ci`, `numParams`, `numMotives`, `numMinors`, `numIndices`,
       `rules`, `args`, `rl`])
  >- (irule DefEq_refl_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_symm_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_redL_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_sort_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_const_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_pi_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_lam_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_lamProp_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_lamConst_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_etaProp_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_appIn_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_app_sound >> simp[] >> metis_tac[])
  >- (solve_model_case DefEq_eta_sound
      [`phi`, `Gamma`, `A1`, `b1`, `b`, `tb`, `A2`, `B`, `t1`] >>
      fs[InferSem_def] >> metis_tac[])
  >- (irule DefEq_proofIrrel_sound >> simp[] >> metis_tac[])
  >- (irule DefEq_lams_sound >> simp[] >> metis_tac[])
  >- (irule DefEqLams_refl_sound >> simp[] >> metis_tac[])
  >- (irule DefEqLams_inner_sound >> simp[] >> metis_tac[])
  >- (irule DefEqLams_outer_sound >> simp[] >> metis_tac[])
  >- (irule DefEqIn_of_sound >> simp[] >> metis_tac[])
  >- (irule DefEqIn_symm_sound >> simp[] >> metis_tac[])
  >- (irule DefEqIn_lam_sound >> simp[] >> metis_tac[])
  >- (irule DefEqIn_eta_sound >> simp[] >> metis_tac[])
  >- (irule Infer_bvar_sound >> simp[] >> metis_tac[])
  >- (irule Infer_sort_sound >> simp[] >> metis_tac[])
  >- (irule Infer_const_sound >> simp[] >> metis_tac[])
  >- (irule Infer_pi_sound >> simp[] >> metis_tac[])
  >- (irule Infer_lam_sound >> simp[] >> metis_tac[])
  >- (irule Infer_app_sound >> simp[] >> metis_tac[])
  >- (irule Infer_letE_sound >> simp[] >> metis_tac[])
QED

(* Lean: Fragment.red_sound  Sound.lean:2173 *)
Theorem red_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma e e'.
  Red lo env Gamma e e' ==>
  RedSem L env M phi Gamma e e'
Proof
  metis_tac[fragment_mutual_sound]
QED
