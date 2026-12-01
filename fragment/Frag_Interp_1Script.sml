Theory Frag_Interp_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2

(* Lean: Fragment.cons_zero  Interp.lean:74 *)
Theorem cons_zero:
  !x rho. cons (x : 'V) rho 0 = x
Proof
  simp[cons_def]
QED

(* Lean: Fragment.shiftE  Interp.lean:77 *)
Definition shiftE_def:
  shiftE (n : num) (k : num) (rho : num -> 'V) =
    (\i. if i < k then rho i else rho (i + n))
End

(* Lean: Fragment.instE  Interp.lean:81 *)
Definition instE_def:
  instE (k : num) (x : 'V) (rho : num -> 'V) =
    (\i. if i < k then rho i else if i = k then x else rho (i - 1))
End

(* Lean: Fragment.shiftE_zero  Interp.lean:85 *)
Theorem shiftE_zero:
  !n (rho : num -> 'V). shiftE n 0 rho = (\i. rho (i + n))
Proof
  simp[shiftE_def]
QED

(* Lean: Fragment.shiftE_zero_zero  Interp.lean:88 *)
Theorem shiftE_zero_zero:
  !(rho : num -> 'V). shiftE 0 0 rho = rho
Proof
  simp[shiftE_zero, FUN_EQ_THM]
QED

(* Lean: Fragment.instE_zero  Interp.lean:91 *)
Theorem instE_zero:
  !x (rho : num -> 'V). instE 0 x rho = cons x rho
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [FUN_EQ_THM] >>
  gen_tac >> rename1 `instE 0 _ _ i = _` >>
  Cases_on `i` >> simp[instE_def, cons_def]
QED

(* Lean: Fragment.cons_shiftE  Interp.lean:94 *)
Theorem cons_shiftE:
  !x n k (rho : num -> 'V).
    cons x (shiftE n k rho) = shiftE n (k + 1) (cons x rho)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [FUN_EQ_THM] >>
  gen_tac >> rename1 `cons _ _ i = _` >>
  Cases_on `i` >> simp[shiftE_def, cons_def, GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: Fragment.cons_instE  Interp.lean:108 *)
Theorem cons_instE:
  !x k y (rho : num -> 'V).
    cons x (instE k y rho) = instE (k + 1) y (cons x rho)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [FUN_EQ_THM] >>
  gen_tac >> rename1 `cons _ _ i = _` >>
  Cases_on `i` >> simp[instE_def, cons_def, GSYM ADD1] >>
  rename1 `if j < k then _ else _` >>
  Cases_on `j` >> simp[cons_def]
QED

(* Lean: Fragment.shiftE_succ_cons  Interp.lean:125 *)
Theorem shiftE_succ_cons:
  !x k (rho : num -> 'V). shiftE (k + 1) 0 (cons x rho) = shiftE k 0 rho
Proof
  simp[shiftE_zero, FUN_EQ_THM, GSYM ADD1, ADD_CLAUSES, cons_def]
QED

(* Lean: Fragment.interp_bvar  Interp.lean:150 *)
Theorem interp_bvar:
  !(L : 'V lib) M phi rho i. SetLib L ==>
    interp L M phi rho (Expr_bvar i) = rho i
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_sort  Interp.lean:151 *)
Theorem interp_sort:
  !(L : 'V lib) M phi rho u. SetLib L ==>
    interp L M phi rho (Expr_sort u) = SetLib_typeU L (Level_eval phi u)
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_const  Interp.lean:153 *)
Theorem interp_const:
  !(L : 'V lib) M phi rho c ls. SetLib L ==>
    interp L M phi rho (Expr_const c ls) = M c (MAP (Level_eval phi) ls)
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_app  Interp.lean:155 *)
Theorem interp_app:
  !(L : 'V lib) M phi rho f a. SetLib L ==>
    interp L M phi rho (Expr_app f a) =
      L.app (interp L M phi rho f) (interp L M phi rho a)
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_lam  Interp.lean:157 *)
Theorem interp_lam:
  !(L : 'V lib) M phi rho A b. SetLib L ==>
    interp L M phi rho (Expr_lam A b) =
      SetLib_lamV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) b)
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_pi  Interp.lean:160 *)
Theorem interp_pi:
  !(L : 'V lib) M phi rho A BB. SetLib L ==>
    interp L M phi rho (Expr_pi A BB) =
      SetLib_piV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) BB)
Proof
  simp[interp_def]
QED

(* Lean: Fragment.interp_letE  Interp.lean:163 *)
Theorem interp_letE:
  !(L : 'V lib) M phi rho TT v b. SetLib L ==>
    interp L M phi rho (Expr_letE TT v b) =
      interp L M phi (cons (interp L M phi rho v) rho) b
Proof
  simp[interp_def]
QED
