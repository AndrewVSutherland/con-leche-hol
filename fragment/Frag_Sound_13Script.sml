Theory Frag_Sound_13
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12

Theorem iota_rule_law_local[local]:
  EnvModel L env M /\ Env_findQ env c = SOME ci /\
  ci.kind = ConstKind_recursor np nm nn ni rules /\ MEM rl rules /\
  rl.inst = NONE /\ Env_findQ env rl.ctor = SOME cij ==>
  RecRuleLaw L M c ci np (np + nm + nn) (np + nm + nn + ni) rl cij
Proof
  strip_tac >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o Q.SPECL [`c`,`ci`,`np`,`nm`,`nn`,`ni`,`rules`] o
     (fn th => List.nth (CONJUNCTS th, 2)) o REWRITE_RULE[EnvModel_def]) >>
  simp[] >> disch_then (qspec_then `rl` mp_tac) >>
  simp[] >> disch_then (qspec_then `cij` mp_tac) >> simp[]
QED

Theorem iota_slot_law_local[local]:
  EnvModel L env M /\ Env_findQ env c = SOME ci /\
  ci.kind = ConstKind_recursor np nm nn ni rules /\ MEM rl rules /\
  Env_findQ env rl.ctor = SOME cij ==>
  RecRuleSlotLaw L M c ci (np + nm + nn + ni) rl cij
Proof
  strip_tac >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o Q.SPECL [`c`,`ci`,`np`,`nm`,`nn`,`ni`,`rules`] o
     (fn th => List.nth (CONJUNCTS th, 5)) o REWRITE_RULE[EnvModel_def]) >>
  simp[] >> disch_then (qspec_then `rl` mp_tac) >>
  simp[] >> disch_then (qspec_then `cij` mp_tac) >> simp[]
QED

Theorem iota_param_cmp_local[local]:
  SetLib L /\ EnvModel L env M /\ Sat L M phi Gamma rho /\ np <= mi /\
  (!a. MEM a margs ==> WellDenoted L M phi rho a) /\
  (!a. MEM a args ==> WellDenoted L M phi rho a) /\
  (!p. MEM p (ZIP (TAKE np margs, TAKE np args)) ==>
       DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  !p. MEM p (ZIP (TAKE np (MAP (interp L M phi rho) margs),
                  TAKE np (MAP (interp L M phi rho) (TAKE mi args)))) ==>
      FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p
Proof
  strip_tac >>
  `MIN np mi = np` by simp[MIN_DEF] >>
  simp[GSYM MAP_TAKE, TAKE_TAKE_MIN] >>
  qspec_then `L` mp_tac cmp_vals >> simp[] >>
  disch_then (qspecl_then [`env`,`M`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`phi`,`Gamma`,`rho`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`TAKE np margs`,`TAKE np args`] mp_tac) >>
  `!a. MEM a (TAKE np margs) ==> WellDenoted L M phi rho a` by metis_tac[MEM_TAKE] >>
  `!a. MEM a (TAKE np args) ==> WellDenoted L M phi rho a` by metis_tac[MEM_TAKE] >>
  simp[]
QED

val iota_rule_tac =
  rpt (gen_tac ORELSE disch_tac) >>
  `RecRuleLaw L M c ci numParams numBefore majorIdx rl cij` by
    (qpat_x_assum `numBefore = _` SUBST1_TAC >>
     qpat_x_assum `majorIdx = _` SUBST1_TAC >>
     irule iota_rule_law_local >> metis_tac[]) >>
  `MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us)` by
    metis_tac[Level_eqList_iff] >>
  `numParams <= majorIdx` by decide_tac >>
  `LENGTH (TAKE majorIdx args) = majorIdx` by
    (simp[LENGTH_TAKE_EQ, MIN_DEF] >> decide_tac) >>
  `!p. MEM p (ZIP (TAKE numParams (MAP (interp L M phi rho) margs),
       TAKE numParams (MAP (interp L M phi rho) (TAKE majorIdx args)))) ==>
       FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by
    (rpt (gen_tac ORELSE disch_tac) >> irule iota_param_cmp_local >> metis_tac[]) >>
  qpat_x_assum `RecRuleLaw L M c ci numParams numBefore majorIdx rl cij`
    (fn law => qpat_x_assum `rl.ctor = cj`
      (fn ctor_eq => mp_tac (PURE_ONCE_REWRITE_RULE [ctor_eq]
        (Q.SPECL [`phi`,`rho`,`us`,`usj`,
                  `MAP (interp L M phi rho) (TAKE majorIdx args)`,
                  `MAP (interp L M phi rho) margs`]
          (REWRITE_RULE[RecRuleLaw_def] law))))) >>
  rpt (impl_tac >- (FIRST_ASSUM ACCEPT_TAC ORELSE (simp[] >> NO_TAC))) >>
  disch_then ACCEPT_TAC

fun iota_core_tac th witnesses =
  rpt strip_tac >> irule th >>
  conj_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  conj_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  qexistsl_tac witnesses >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >> TRY decide_tac >>
  TRY (simp[] >> NO_TAC)

val iota_prop_tac =
  `Level_eval phi u = 0` by
    (qspecl_then [`phi`,`lo`] mp_tac eval_eq_of_oracle >> simp[Level_eval_def] >>
     disch_then (qspecl_then [`u`,`Level_zero`] mp_tac) >> simp[Level_eval_def]) >>
  simp[]

val iota_slot_tac =
  `RecRuleSlotLaw L M c ci majorIdx rl cij` by
    (qpat_x_assum `majorIdx = _` SUBST1_TAC >>
     irule iota_slot_law_local >> metis_tac[]) >>
  `MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us)` by
    metis_tac[Level_eqList_iff] >>
  qspec_then `L` mp_tac Red_slot_of_law >> simp[] >>
  disch_then (qspecl_then [`env`,`M`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`phi`,`Gamma`,`c`,`us`,`ci`,`args`,`majorIdx`,`dM`,
                         `rl`,`usj`,`cij`,`margs`] mp_tac) >> simp[]

val iota_strict_tac =
  qspec_then `L` mp_tac Red_strict_dom >> impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`env`,`M`] mp_tac) >> impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`phi`,`lo`] mp_tac) >> impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`Gamma`,`c`,`us`,`ci`,`args`,`majorIdx`,`dM`,`bM`,
                         `I0`,`ls0`,`dargs`,`ci0`,`nP0`,`nI0`,`cs0`,`S0`] mp_tac) >>
  simp[]

(* Lean: Fragment.Red.iota_sound  Sound.lean:1791 *)
Theorem Red_iota_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij margs rl dM bM tM doms' tys'
    numBefore majorIdx residual II lsI rps ridx.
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
  rl.inst = NONE ==>
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = numParams + rl.nfields ==>
  Expr_hasPis cij.type (numParams + rl.nfields) ==>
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
  Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) ==>
  (!p.
    MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = numParams ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP numParams margs))
Proof
  iota_core_tac Red_iota_core
    [`II`,`bM`,`ci`,`cij`,`cj`,`dM`,`doms'`,`lsI`,`major`,
     `majorIdx`,`residual`,`ridx`,`rps`,`tM`,`tys'`,`usj`] >>
  iota_rule_tac
QED

(* Lean: Fragment.Red.iotaProp_sound  Sound.lean:1842 *)
Theorem Red_iotaProp_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij margs rl dM bM doms' tys'
    numBefore majorIdx residual II lsI rps ridx Ii u.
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
  rl.inst = NONE ==>
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = numParams + rl.nfields ==>
  Expr_hasPis cij.type (numParams + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' ==>
  LENGTH tys' = LENGTH doms' ==>
  (!p.
    MEM p (ZIP (margs, tys')) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys', doms')) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) ==>
  (!p.
    MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = numParams ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Env_findQ env II = SOME Ii ==>
  LENGTH lsI = LENGTH Ii.lparams ==>
  Expr_hasPis Ii.type (LENGTH (rps ++ ridx)) ==>
  Expr_piResidual (Expr_instL Ii.lparams lsI Ii.type) (rps ++ ridx) = SOME (Expr_sort u) ==>
  lo.eq u Level_zero ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP numParams margs))
Proof
  iota_core_tac Red_iota_core_prop
    [`II`,`Ii`,`bM`,`ci`,`cij`,`cj`,`dM`,`doms'`,`lsI`,`major`,
     `majorIdx`,`residual`,`ridx`,`rps`,`tys'`,`u`,`usj`] >>
  ((iota_rule_tac >> NO_TAC) ORELSE iota_prop_tac)
QED

(* Lean: Fragment.Red.iotaSlot_sound  Sound.lean:1899 *)
Theorem Red_iotaSlot_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij margs rl dM bM doms' tys'
    numBefore majorIdx residual II lsI rps ridx.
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
  rl.inst = NONE ==>
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = numParams + rl.nfields ==>
  Expr_hasPis cij.type (numParams + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' ==>
  LENGTH tys' = LENGTH doms' ==>
  (!p.
    MEM p (ZIP (margs, tys')) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys', doms')) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) ==>
  (!p.
    MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = numParams ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP numParams margs))
Proof
  iota_core_tac Red_iota_core_slot
    [`II`,`bM`,`ci`,`cij`,`cj`,`dM`,`doms'`,`lsI`,`major`,
     `majorIdx`,`residual`,`ridx`,`rps`,`tys'`,`usj`] >>
  ((iota_rule_tac >> NO_TAC) ORELSE iota_slot_tac)
QED

(* Lean: Fragment.Red.iotaStrict_sound  Sound.lean:1956 *)
Theorem Red_iotaStrict_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci numParams numMotives numMinors numIndices rules args major cj usj cij margs rl dM bM I0 ls0 dargs ci0
    nP0 nI0 cs0 S0 numBefore majorIdx residual II lsI rps ridx.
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
  rl.inst = NONE ==>
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  LENGTH margs = numParams + rl.nfields ==>
  Expr_hasPis cij.type (numParams + rl.nfields) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  dM = Expr_mkAppN (Expr_const I0 ls0) dargs ==>
  Env_findQ env I0 = SOME ci0 ==>
  ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 ==>
  LENGTH ls0 = LENGTH ci0.lparams ==>
  LENGTH dargs = nP0 + nI0 ==>
  Expr_hasPis ci0.type (nP0 + nI0) ==>
  lo.le (Level_succ Level_zero) (Level_subst ci0.lparams ls0 S0.toIndBase.sort) ==>
  Level_eqList lo usj (DROP (LENGTH us - LENGTH usj) us) ==>
  (!p.
    MEM p (ZIP (TAKE numParams margs, TAKE numParams args)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = numParams ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args ++ DROP numParams margs))
Proof
  iota_core_tac Red_iota_core_strict
    [`II`,`bM`,`ci`,`cij`,`cj`,`dM`,`lsI`,`major`,
     `majorIdx`,`residual`,`ridx`,`rps`,`usj`] >>
  ((iota_rule_tac >> NO_TAC) ORELSE iota_strict_tac)
QED
