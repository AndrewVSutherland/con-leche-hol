Theory Frag_Sound_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3

(* Lean: Fragment.eval_eq_of_oracle  Sound.lean:61 *)
Theorem eval_eq_of_oracle:
  !phi lo.
  LevelOracle lo ==>
  !u v.
  lo.eq u v ==>
  Level_eval phi u = Level_eval phi v
Proof
  simp[LevelOracle_def] >> metis_tac[]
QED

(* Lean: Fragment.List.take_append_getD  Sound.lean:66 *)
Theorem List_take_append_getD:
  !d l n.
  LENGTH l = n + 1 ==>
  l = TAKE n l ++ [List_getD l n d]
Proof
  gen_tac >> Induct_on `l` >> simp[] >> Cases_on `n` >>
  gvs[List_getD_def, oEL_def, Option_getD_def]
QED

(* Lean: Fragment.fn_ne_pt  Sound.lean:78 *)
Theorem fn_ne_pt:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi f a rho.
  interp L M phi rho (Expr_app f a) <> L.pt ==>
  interp L M phi rho f <> L.pt
Proof
  rpt strip_tac >>
  `!x. L.app L.pt x = L.pt` by fs[SetLib_def] >>
  qpat_x_assum `interp L M phi rho (Expr_app f a) <> L.pt` mp_tac >>
  asm_simp_tac std_ss [interp_app]
QED

(* Lean: Fragment.Red.refl_sound  Sound.lean:87 *)
Theorem Red_refl_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma e. RedSem L env M phi Gamma e e
Proof
  simp[RedSem_def]
QED

(* Lean: Fragment.Red.trans_sound  Sound.lean:90 *)
Theorem Red_trans_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma e1 e2 e3.
  RedSem L env M phi Gamma e1 e2 ==>
  RedSem L env M phi Gamma e2 e3 ==>
  RedSem L env M phi Gamma e1 e3
Proof
  rw[RedSem_def] >> metis_tac[]
QED

(* Lean: Fragment.Red.appFn_sound  Sound.lean:97 *)
Theorem Red_appFn_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma f f' a.
  RedSem L env M phi Gamma f f' ==>
  RedSem L env M phi Gamma (Expr_app f a) (Expr_app f' a)
Proof
  rpt strip_tac >> fs[RedSem_def] >> rpt strip_tac >>
  qpat_x_assum `WellDenoted L M phi rho (Expr_app f a)` mp_tac >>
  asm_simp_tac std_ss [WellDenoted_app] >> strip_tac >>
  `interp L M phi rho f <> L.pt` by (irule fn_ne_pt >> metis_tac[]) >>
  `WellDenoted L M phi rho f' /\ interp L M phi rho f = interp L M phi rho f'`
    by metis_tac[] >>
  asm_simp_tac std_ss [WellDenoted_app, interp_app] >> metis_tac[]
QED

(* Lean: Fragment.Red.beta_sound  Sound.lean:107 *)
Theorem Red_beta_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A b a. RedSem L env M phi Gamma (Expr_app (Expr_lam A b) a) (Expr_inst b a 0)
Proof
  simp[RedSem_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `WellDenoted L M phi rho (Expr_app (Expr_lam A b) a)` mp_tac >>
  asm_simp_tac std_ss [WellDenoted_app, WellDenoted_lam] >> strip_tac >>
  `interp L M phi rho (Expr_lam A b) <> L.pt`
    by (irule fn_ne_pt >> metis_tac[]) >>
  `interp L M phi rho (Expr_lam A b) =
     L.graph (\x. interp L M phi (cons x rho) b) (interp L M phi rho A)` by
    (qpat_x_assum `interp L M phi rho (Expr_lam A b) <> L.pt` mp_tac >>
     asm_simp_tac std_ss [interp_lam, SetLib_lamV_eq_graph]) >>
  `L.Mem (interp L M phi rho a) (interp L M phi rho A)` by
    (qpat_x_assum `SetLib_AppliesTo L _ _` mp_tac >>
     asm_simp_tac std_ss [SetLib_appliesTo_graph]) >>
  qpat_x_assum `interp L M phi rho (Expr_lam A b) = _` kall_tac >>
  conj_tac
  >- (asm_simp_tac std_ss [WellDenoted_inst0] >> metis_tac[]) >>
  asm_simp_tac std_ss [interp_app, interp_lam, SetLib_app_lamV, interp_inst0]
QED

(* Lean: Fragment.Red.zeta_sound  Sound.lean:127 *)
Theorem Red_zeta_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT v b. RedSem L env M phi Gamma (Expr_letE TT v b) (Expr_inst b v 0)
Proof
  simp[RedSem_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `WellDenoted L M phi rho (Expr_letE TT v b)` mp_tac >>
  asm_simp_tac std_ss [WellDenoted_letE, interp_zeta] >> strip_tac >>
  asm_simp_tac std_ss [WellDenoted_inst0]
QED

(* Lean: Fragment.Red.delta_sound  Sound.lean:137 *)
Theorem Red_delta_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c ls ci v.
  Env_findQ env c = SOME ci ==>
  ConstInfo_valueQ ci = SOME v ==>
  LENGTH ls = LENGTH ci.lparams ==>
  RedSem L env M phi Gamma (Expr_const c ls) (Expr_instL ci.lparams ls v)
Proof
  rw[RedSem_def, interp_const] >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [EnvModel_def]) >>
  disch_then (qspecl_then [`c`, `ci`, `v`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`phi`, `rho`, `ls`] mp_tac) >>
  simp[EQ_SYM_EQ]
QED

(* Lean: Fragment.DefEq.refl_sound  Sound.lean:151 *)
Theorem DefEq_refl_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma a. DefEqSem L env M phi Gamma a a
Proof
  simp[DefEqSem_def]
QED

(* Lean: Fragment.DefEq.symm_sound  Sound.lean:154 *)
Theorem DefEq_symm_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma a b.
  DefEqSem L env M phi Gamma a b ==>
  DefEqSem L env M phi Gamma b a
Proof
  rw[DefEqSem_def] >> metis_tac[]
QED

(* Lean: Fragment.DefEq.redL_sound  Sound.lean:158 *)
Theorem DefEq_redL_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma a a' b.
  RedSem L env M phi Gamma a a' ==>
  DefEqSem L env M phi Gamma a' b ==>
  DefEqSem L env M phi Gamma a b
Proof
  rw[RedSem_def, DefEqSem_def] >> metis_tac[]
QED

(* Lean: Fragment.DefEq.sort_sound  Sound.lean:166 *)
Theorem DefEq_sort_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma u v.
  lo.eq u v ==>
  DefEqSem L env M phi Gamma (Expr_sort u) (Expr_sort v)
Proof
  rw[DefEqSem_def, interp_sort] >> metis_tac[eval_eq_of_oracle]
QED

(* Lean: Fragment.DefEq.const_sound  Sound.lean:170 *)
Theorem DefEq_const_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma c ls ls'.
  Level_eqList lo ls ls' ==>
  DefEqSem L env M phi Gamma (Expr_const c ls) (Expr_const c ls')
Proof
  rw[DefEqSem_def, interp_const] >>
  qpat_x_assum `Level_eqList lo ls ls'` mp_tac >>
  asm_simp_tac std_ss [Level_eqList_iff] >> metis_tac[]
QED
