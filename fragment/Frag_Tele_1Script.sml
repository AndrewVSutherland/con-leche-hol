Theory Frag_Tele_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_EnvModel_1

(* Lean: Fragment.consList  Tele.lean:64 *)
Definition consList_def:
  (consList ([] : 'V list) (rho : num -> 'V) = rho) /\
  (consList (v :: vs) rho = cons v (consList vs rho))
End

(* Lean: Fragment.consList_nil  Tele.lean:69 *)
Theorem consList_nil:
  !rho : num -> 'V. consList [] rho = rho
Proof
  simp[consList_def]
QED

(* Lean: Fragment.consList_cons  Tele.lean:70 *)
Theorem consList_cons:
  !v vs rho. consList (v :: vs) rho = cons v (consList vs rho)
Proof
  simp[consList_def]
QED

(* Lean: Fragment.consList_append  Tele.lean:73 *)
Theorem consList_append:
  !vs ws rho. consList (vs ++ ws) rho = consList vs (consList ws rho)
Proof
  Induct_on `vs` >> simp[consList_def]
QED

(* Lean: Fragment.consList_lt  Tele.lean:79 *)
Theorem consList_lt:
  !vs rho i. i < LENGTH vs ==> consList vs rho i = EL i vs
Proof
  Induct_on `vs` >> simp[] >> rpt gen_tac >> Cases_on `i` >>
  simp[consList_def, cons_def, EL]
QED

(* Lean: Fragment.consList_agree_lt  Tele.lean:88 *)
Theorem consList_agree_lt:
  !vs rho rho' i. i < LENGTH vs ==> consList vs rho i = consList vs rho' i
Proof
  simp[consList_lt]
QED

(* Lean: Fragment.consList_ge  Tele.lean:95 *)
Theorem consList_ge:
  !vs rho i. consList vs rho (i + LENGTH vs) = rho i
Proof
  Induct_on `vs` >> simp[consList_def, ADD_CLAUSES, cons_def]
QED

(* Lean: Fragment.shiftE_consList  Tele.lean:103 *)
Theorem shiftE_consList:
  !vs rho. shiftE (LENGTH vs) 0 (consList vs rho) = rho
Proof
  simp[FUN_EQ_THM, shiftE_def, consList_ge]
QED

(* Lean: Fragment.shiftE_consList'  Tele.lean:109 *)
Theorem shiftE_consList':
  !vs k. LENGTH vs = k ==> !rho. shiftE k 0 (consList vs rho) = rho
Proof
  rpt strip_tac >> gvs[shiftE_consList]
QED

Theorem instE_zero_local[local]:
  !x (rho : num -> 'V). instE 0 x rho = cons x rho
Proof
  rw[FUN_EQ_THM] >> rename1 `instE _ _ _ i = _` >>
  Cases_on `i` >> simp[instE_def, cons_def]
QED

Theorem instE_suc_local[local]:
  !v k x (rho : num -> 'V).
    instE (SUC k) x (cons v rho) = cons v (instE k x rho)
Proof
  rw[FUN_EQ_THM] >> rename1 `instE _ _ _ i = _` >>
  Cases_on `i` >> simp[instE_def, cons_def] >>
  Cases_on `n` >> simp[cons_def] >> rw[] >> fs[]
QED

(* Lean: Fragment.instE_consList  Tele.lean:112 *)
Theorem instE_consList:
  !vs x rho. instE (LENGTH vs) x (consList vs rho) = consList vs (cons x rho)
Proof
  Induct_on `vs` >> simp[consList_def, instE_zero_local, instE_suc_local]
QED

(* Lean: Fragment.interp_mkAppN_appList  Tele.lean:126 *)
Theorem interp_mkAppN_appList:
  !L. SetLib L ==> !M phi rho f args.
    interp L M phi rho (Expr_mkAppN f args) =
    appList L (interp L M phi rho f) (MAP (interp L M phi rho) args)
Proof
  PURE_REWRITE_TAC [Expr_mkAppN_def, appList_def] >>
  rpt strip_tac >> qid_spec_tac `f` >> Induct_on `args` >> simp[interp_def]
QED

(* Lean: Fragment.Expr.getAppFn  Tele.lean:135 *)
Definition Expr_getAppFn_def:
  (Expr_getAppFn (Expr_app f a) = Expr_getAppFn f) /\
  (Expr_getAppFn e = e)
End

(* Lean: Fragment.Expr.getAppArgs  Tele.lean:140 *)
Definition Expr_getAppArgs_def:
  (Expr_getAppArgs (Expr_app f a) = Expr_getAppArgs f ++ [a]) /\
  (Expr_getAppArgs e = [])
End

(* Lean: Fragment.Expr.getAppFn_mkAppN  Tele.lean:145 *)
Theorem Expr_getAppFn_mkAppN:
  !f args. Expr_getAppFn (Expr_mkAppN f args) = Expr_getAppFn f
Proof
  PURE_REWRITE_TAC [Expr_mkAppN_def] >>
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >> simp[Expr_getAppFn_def]
QED

(* Lean: Fragment.Expr.getAppArgs_mkAppN  Tele.lean:150 *)
Theorem Expr_getAppArgs_mkAppN:
  !f args. Expr_getAppArgs (Expr_mkAppN f args) = Expr_getAppArgs f ++ args
Proof
  PURE_REWRITE_TAC [Expr_mkAppN_def] >>
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >>
  simp[Expr_getAppArgs_def, APPEND_ASSOC]
QED

(* Lean: Fragment.Expr.mkAppN_const_inj  Tele.lean:156 *)
Theorem Expr_mkAppN_const_inj:
  !c c' ls ls' args bs.
    Expr_mkAppN (Expr_const c ls) args = Expr_mkAppN (Expr_const c' ls') bs ==>
    c = c' /\ ls = ls' /\ args = bs
Proof
  rpt gen_tac >> disch_then (fn th =>
    mp_tac (AP_TERM ``Expr_getAppFn`` th) >>
    mp_tac (AP_TERM ``Expr_getAppArgs`` th)) >>
  simp[Expr_getAppFn_mkAppN, Expr_getAppArgs_mkAppN,
       Expr_getAppFn_def, Expr_getAppArgs_def]
QED

(* Lean: Fragment.Expr.mkAppN_inst  Tele.lean:167 *)
Theorem Expr_mkAppN_inst:
  !a k f args.
    Expr_inst (Expr_mkAppN f args) a k =
    Expr_mkAppN (Expr_inst f a k) (MAP (\x. Expr_inst x a k) args)
Proof
  PURE_REWRITE_TAC [Expr_mkAppN_def] >>
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >> simp[Expr_inst_def]
QED
