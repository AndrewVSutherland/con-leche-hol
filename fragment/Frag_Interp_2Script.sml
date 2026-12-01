Theory Frag_Interp_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1

(* Lean: Fragment.interp_liftN  Interp.lean:176 *)
Theorem interp_liftN:
  !(L : 'V lib) M phi n e k rho. SetLib L ==>
    interp L M phi rho (Expr_liftN n e k) = interp L M phi (shiftE n k rho) e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `rho` >> qid_spec_tac `k` >>
  Induct_on `e` >>
  simp[Expr_liftN_def, interp_bvar, interp_sort, interp_const, interp_app,
       interp_lam, interp_pi, interp_letE, GSYM cons_shiftE] >> rw[shiftE_def]
QED

(* Lean: Fragment.interp_inst  Interp.lean:206 *)
Theorem interp_inst:
  !(L : 'V lib) M phi e a k rho. SetLib L ==>
    interp L M phi rho (Expr_inst e a k) =
      interp L M phi (instE k (interp L M phi (shiftE k 0 rho) a) rho) e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `rho` >> qid_spec_tac `k` >>
  qid_spec_tac `a` >> Induct_on `e` >>
  simp[Expr_inst_def, interp_bvar, interp_sort, interp_const, interp_app,
       interp_lam, interp_pi, interp_letE, GSYM cons_instE, shiftE_succ_cons] >>
  rw[instE_def, interp_bvar, interp_liftN]
QED

(* Lean: Fragment.interp_inst0  Interp.lean:242 *)
Theorem interp_inst0:
  !(L : 'V lib) M phi e a rho. SetLib L ==>
    interp L M phi rho (Expr_inst e a 0) =
      interp L M phi (cons (interp L M phi rho a) rho) e
Proof
  simp[interp_inst, shiftE_zero_zero, instE_zero]
QED

(* Lean: Fragment.interp_zeta  Interp.lean:248 *)
Theorem interp_zeta:
  !(L : 'V lib) M phi TT v b rho. SetLib L ==>
    interp L M phi rho (Expr_letE TT v b) = interp L M phi rho (Expr_inst b v 0)
Proof
  simp[interp_letE, interp_inst0]
QED

(* Lean: Fragment.interp_instL  Interp.lean:255 *)
Theorem interp_instL:
  !(L : 'V lib) M phi ps ls e rho. SetLib L ==>
    interp L M phi rho (Expr_instL ps ls e) =
      interp L M (Level_substVal phi ps ls) rho e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `rho` >> Induct_on `e` >>
  simp[Expr_instL_def, interp_bvar, interp_sort, interp_const, interp_app,
       interp_lam, interp_pi, interp_letE, MAP_MAP_o, o_DEF, Level_eval_subst] >>
  rpt gen_tac >> AP_TERM_TAC >>
  `((\x. Level_eval (Level_substVal phi ps ls) x) =
    Level_eval (Level_substVal phi ps ls))` by simp[FUN_EQ_THM] >>
  asm_rewrite_tac[]
QED
