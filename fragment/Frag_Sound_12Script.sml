Theory Frag_Sound_12
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11

Theorem sound12_const_type:
  SetLib L /\ EnvModel L env M /\ Env_findQ env c = SOME ci /\
  LENGTH us = LENGTH ci.lparams ==>
  WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
  L.Mem (interp L M phi rho (Expr_const c us))
    (interp L M phi rho (Expr_instL ci.lparams us ci.type))
Proof
  strip_tac >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [EnvModel_def]) >>
  disch_then (qspecl_then [`c`,`ci`] mp_tac) >>
  simp[interp_const] >>
  disch_then (qspecl_then [`phi`,`rho`,`us`] mp_tac) >> simp[]
QED

Theorem sound12_const_fit:
  SetLib L /\ EnvModel L env M /\ Env_findQ env c = SOME ci /\
  LENGTH us = LENGTH ci.lparams /\ Expr_hasPis ci.type (LENGTH args) /\
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) /\
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
  TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) args
Proof
  strip_tac >>
  `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
   L.Mem (interp L M phi rho (Expr_const c us))
     (interp L M phi rho (Expr_instL ci.lparams us ci.type))`
    by (irule sound12_const_type >> metis_tac[]) >>
  irule teleFit_of_ne_pt >>
  simp[Expr_hasPis_instL] >> metis_tac[]
QED

Theorem sound12_const_fitV:
  SetLib L /\ EnvModel L env M /\ Env_findQ env c = SOME ci /\
  LENGTH us = LENGTH ci.lparams /\ Expr_hasPis ci.type (LENGTH args) /\
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) /\
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
  TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
    (MAP (interp L M phi rho) args)
Proof
  strip_tac >> irule teleFitV_of_teleFit >> simp[Expr_hasPis_instL] >>
  irule sound12_const_fit >> metis_tac[]
QED

(* Lean: Fragment.Red.app_fib  Sound.lean:1603 *)
Theorem Red_app_fib:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho II ls zs ci nP nI cs SS.
  Env_findQ env II = SOME ci ==>
  ci.kind = ConstKind_induct nP nI cs SS ==>
  LENGTH ls = LENGTH ci.lparams ==>
  LENGTH zs = nP + nI ==>
  Expr_hasPis ci.type (nP + nI) ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const II ls) zs) ==>
  interp L M phi rho (Expr_mkAppN (Expr_const II ls) zs) <> L.pt ==>
  SetLib_Fib L (Level_eval phi (Level_subst ci.lparams ls SS.toIndBase.sort) = 0) (interp L M phi rho (Expr_mkAppN
    (Expr_const II ls) zs))
Proof
  rpt strip_tac >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams ls ci.type)
     (MAP (interp L M phi rho) zs)`
    by (irule sound12_const_fitV >> fs[] >> metis_tac[]) >>
  simp[interp_mkAppN_appList, interp_const] >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [EnvModel_def]) >>
  disch_then (qspecl_then [`II`,`ci`,`nP`,`nI`,`cs`,`SS`] mp_tac) >>
  simp[IndFibLaw_def] >>
  disch_then (qspecl_then [`phi`,`rho`,`ls`,`MAP (interp L M phi rho) zs`] mp_tac) >>
  simp[]
QED

(* Lean: Fragment.Red.dom_fib  Sound.lean:1625 *)
Theorem Red_dom_fib:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args majorIdx dM bM I0 ls0 dargs ci0 nP0 nI0 cs0 S0.
  Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  dM = Expr_mkAppN (Expr_const I0 ls0) dargs ==>
  Env_findQ env I0 = SOME ci0 ==>
  ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 ==>
  LENGTH ls0 = LENGTH ci0.lparams ==>
  LENGTH dargs = nP0 + nI0 ==>
  Expr_hasPis ci0.type (nP0 + nI0) ==>
  !rho.
  Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
  SetLib_Fib L (Level_eval phi (Level_subst ci0.lparams ls0 S0.toIndBase.sort) = 0) (interp L M phi rho dM)
Proof
  rpt strip_tac >>
  `args = TAKE majorIdx args ++ [List_getD args majorIdx (Expr_bvar 0)]`
    by (irule List_take_append_getD >> simp[]) >>
  `Expr_mkAppN (Expr_const c us) args =
     Expr_app (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))
       (List_getD args majorIdx (Expr_bvar 0))`
    by (qpat_assum `args = _ ++ _`
          (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
        simp[Expr_mkAppN_append, Expr_mkAppN_def]) >>
  `!a. MEM a (TAKE majorIdx args) ==> WellDenoted L M phi rho a`
    by (rpt strip_tac >>
        `MEM a args` by metis_tac[MEM_TAKE] >>
        metis_tac[WellDenoted_mkAppN]) >>
  `TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args)`
    by (irule sound12_const_fit >>
        fs[LENGTH_TAKE_EQ] >>
        metis_tac[Expr_hasPis_of_succ, WellDenoted_app, fn_ne_pt]) >>
  `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type)`
    by metis_tac[sound12_const_type] >>
  `WellDenoted L M phi rho (Expr_pi dM bM)`
    by (irule WellDenoted_piResidual >> metis_tac[]) >>
  `WellDenoted L M phi rho dM /\ SetLib_IsTy L (interp L M phi rho dM)`
    by metis_tac[WellDenoted_pi] >>
  `interp L M phi rho dM <> L.pt` by metis_tac[SetLib_IsTy_ne_pt] >>
  qpat_x_assum `dM = Expr_mkAppN _ _` SUBST_ALL_TAC >>
  irule Red_app_fib >> metis_tac[]
QED

(* Lean: Fragment.Red.strict_dom  Sound.lean:1679 *)
Theorem Red_strict_dom:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c us ci args majorIdx dM bM I0 ls0 dargs ci0 nP0 nI0 cs0 S0.
  Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  dM = Expr_mkAppN (Expr_const I0 ls0) dargs ==>
  Env_findQ env I0 = SOME ci0 ==>
  ci0.kind = ConstKind_induct nP0 nI0 cs0 S0 ==>
  LENGTH ls0 = LENGTH ci0.lparams ==>
  LENGTH dargs = nP0 + nI0 ==>
  Expr_hasPis ci0.type (nP0 + nI0) ==>
  lo.le (Level_succ Level_zero) (Level_subst ci0.lparams ls0 S0.toIndBase.sort) ==>
  !rho.
  Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
  SetLib_Strict L (interp L M phi rho dM)
Proof
  rpt strip_tac >>
  `Level_eval phi (Level_subst ci0.lparams ls0 S0.toIndBase.sort) <> 0`
    by (qpat_x_assum `LevelOracle lo`
          (strip_assume_tac o REWRITE_RULE [LevelOracle_def]) >>
        qpat_x_assum `!a b. lo.le a b <=> _`
          (qspecl_then [`Level_succ Level_zero`,
                       `Level_subst ci0.lparams ls0 S0.toIndBase.sort`] mp_tac) >>
        simp[] >> disch_then (qspec_then `phi` mp_tac) >>
        simp[Level_eval_def, DECIDE ``1 <= n <=> n <> 0``]) >>
  qpat_assum `SetLib L` (fn h =>
    qpat_assum `EnvModel L env M` (fn hm =>
      mp_tac (MATCH_MP (Q.SPECL [`env`,`M`] (MATCH_MP Red_dom_fib h)) hm))) >>
  disch_then (qspecl_then [`phi`,`Gamma`,`c`,`us`,`ci`,`args`,`majorIdx`,
                           `dM`,`bM`,`I0`,`ls0`,`dargs`,`ci0`,`nP0`,`nI0`,
                           `cs0`,`S0`] mp_tac) >>
  simp[SetLib_Fib_def] >> disch_then (qspec_then `rho` mp_tac) >> simp[]
QED

(* Lean: Fragment.Red.slot_of_law  Sound.lean:1708 *)
Theorem Red_slot_of_law:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args majorIdx dM rl usj cij margs.
  Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  LENGTH usj = LENGTH cij.lparams ==>
  RecRuleSlotLaw L M c ci majorIdx rl cij ==>
  (rl.inst = NONE ==>
    MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us)) ==>
  !rho.
  Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
  (!a.
    MEM a margs ==>
    WellDenoted L M phi rho a) ==>
  TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs ==>
  L.Mem (interp L M phi rho (List_getD args majorIdx (Expr_bvar 0))) (interp L M phi rho dM) ==>
  interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) = L.pt ==>
  interp L M phi rho (Expr_mkAppN (Expr_const rl.ctor usj) margs) = L.pt
Proof
  rpt strip_tac >>
  `args = TAKE majorIdx args ++ [List_getD args majorIdx (Expr_bvar 0)]`
    by (irule List_take_append_getD >> simp[]) >>
  `MAP (interp L M phi rho) args =
     MAP (interp L M phi rho) (TAKE majorIdx args) ++ [L.pt]`
    by (qpat_assum `args = _ ++ _`
          (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (MAP (interp L M phi rho) args)`
    by (irule sound12_const_fitV >> fs[] >> metis_tac[]) >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (MAP (interp L M phi rho) (TAKE majorIdx args) ++ [L.pt])`
    by metis_tac[] >>
  `LENGTH (MAP (interp L M phi rho) (TAKE majorIdx args)) = majorIdx`
    by simp[LENGTH_TAKE_EQ] >>
  qpat_x_assum `RecRuleSlotLaw L M c ci majorIdx rl cij`
    (mp_tac o REWRITE_RULE [RecRuleSlotLaw_def]) >>
  disch_then (qspecl_then [`phi`,`rho`,`us`,`usj`,
    `MAP (interp L M phi rho) (TAKE majorIdx args)`,
    `MAP (interp L M phi rho) margs`] mp_tac) >>
  simp[interp_mkAppN_appList, interp_const] >> strip_tac >>
  qpat_x_assum `interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt`
    mp_tac >>
  simp[interp_mkAppN_appList, interp_const]
QED

(* Lean: Fragment.Red.iotaK_core_sem  Sound.lean:1754 *)
Theorem Red_iotaK_core_sem:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args rl numBefore majorIdx.
  Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  RecRuleLawK L M c ci numBefore majorIdx rl ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN (Expr_instL ci.lparams us rl.rhs) (TAKE
    numBefore args))
Proof
  simp[RedSem_def] >> rpt (gen_tac ORELSE disch_tac) >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (MAP (interp L M phi rho) args)`
    by (irule sound12_const_fitV >> fs[] >> metis_tac[]) >>
  `appList L (M c (MAP (Level_eval phi) us)) (MAP (interp L M phi rho) args) <> L.pt`
    by (qpat_assum `SetLib L` (fn hl =>
          qpat_assum `interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt`
            (ACCEPT_TAC o SIMP_RULE (srw_ss()) [hl, interp_mkAppN_appList, interp_const]))) >>
  qpat_x_assum `RecRuleLawK L M c ci numBefore majorIdx rl`
    (mp_tac o REWRITE_RULE [RecRuleLawK_def]) >>
  disch_then (qspecl_then [`phi`,`rho`,`us`,`MAP (interp L M phi rho) args`] mp_tac) >>
  simp[] >> strip_tac >> conj_tac
  >- (irule WellDenoted_mkAppN_of_spineOk >> simp[MAP_TAKE] >>
      metis_tac[WellDenoted_mkAppN, MEM_TAKE]) >>
  simp[interp_mkAppN_appList, interp_const, MAP_TAKE]
QED
