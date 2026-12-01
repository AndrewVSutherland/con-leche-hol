Theory Frag_Hygiene_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_WellDenoted_1

(* Lean: Fragment.Level.paramsIn_succ  Hygiene.lean:45 *)
Theorem Level_paramsIn_succ:
  !ps l. Level_paramsIn ps (Level_succ l) = Level_paramsIn ps l
Proof
  simp[Level_paramsIn_def]
QED

(* Lean: Fragment.Level.paramsIn_param  Hygiene.lean:51 *)
Theorem Level_paramsIn_param:
  !ps n. Level_paramsIn ps (Level_param n) = MEM n ps
Proof
  simp[Level_paramsIn_def]
QED

(* Lean: Fragment.Level.eval_congr  Hygiene.lean:54 *)
Theorem Level_eval_congr:
  !ps phi phi'.
    (!n. MEM n ps ==> phi n = phi' n) ==>
    !l. Level_paramsIn ps l ==> Level_eval phi l = Level_eval phi' l
Proof
  rpt gen_tac >> strip_tac >> Induct_on `l` >>
  simp[Level_paramsIn_def, Level_eval_def] >> rw[]
QED

(* Lean: Fragment.Expr.closedAt_bvar  Hygiene.lean:77 *)
Theorem Expr_closedAt_bvar:
  !k i. Expr_closedAt k (Expr_bvar i) = (i < k)
Proof
  simp[Expr_closedAt_def]
QED

(* Lean: Fragment.Expr.closedAt_app  Hygiene.lean:81 *)
Theorem Expr_closedAt_app:
  !k f a. Expr_closedAt k (Expr_app f a) =
          (Expr_closedAt k f /\ Expr_closedAt k a)
Proof
  simp[Expr_closedAt_def]
QED

(* Lean: Fragment.Expr.closedAt_lam  Hygiene.lean:83 *)
Theorem Expr_closedAt_lam:
  !k A b. Expr_closedAt k (Expr_lam A b) =
          (Expr_closedAt k A /\ Expr_closedAt (k + 1) b)
Proof
  simp[Expr_closedAt_def]
QED

(* Lean: Fragment.Expr.closedAt_pi  Hygiene.lean:85 *)
Theorem Expr_closedAt_pi:
  !k A B. Expr_closedAt k (Expr_pi A B) =
          (Expr_closedAt k A /\ Expr_closedAt (k + 1) B)
Proof
  simp[Expr_closedAt_def]
QED

(* Lean: Fragment.Expr.consts_const  Hygiene.lean:92 *)
Theorem Expr_consts_const:
  !c ls. Expr_consts (Expr_const c ls) = [c]
Proof
  simp[Expr_consts_def]
QED

(* Lean: Fragment.Expr.consts_app  Hygiene.lean:93 *)
Theorem Expr_consts_app:
  !f a. Expr_consts (Expr_app f a) = Expr_consts f ++ Expr_consts a
Proof
  simp[Expr_consts_def]
QED

(* Lean: Fragment.Expr.consts_lam  Hygiene.lean:94 *)
Theorem Expr_consts_lam:
  !A b. Expr_consts (Expr_lam A b) = Expr_consts A ++ Expr_consts b
Proof
  simp[Expr_consts_def]
QED

(* Lean: Fragment.Expr.consts_pi  Hygiene.lean:96 *)
Theorem Expr_consts_pi:
  !A B. Expr_consts (Expr_pi A B) = Expr_consts A ++ Expr_consts B
Proof
  simp[Expr_consts_def]
QED

(* Lean: Fragment.Expr.consts_letE  Hygiene.lean:98 *)
Theorem Expr_consts_letE:
  !TT v b. Expr_consts (Expr_letE TT v b) =
           (Expr_consts TT ++ Expr_consts v) ++ Expr_consts b
Proof
  simp[Expr_consts_def,APPEND_ASSOC]
QED

(* Lean: Fragment.Expr.lparamsIn_sort  Hygiene.lean:102 *)
Theorem Expr_lparamsIn_sort:
  !ps u. Expr_lparamsIn ps (Expr_sort u) = Level_paramsIn ps u
Proof
  simp[Expr_lparamsIn_def]
QED

(* Lean: Fragment.Expr.lparamsIn_app  Hygiene.lean:106 *)
Theorem Expr_lparamsIn_app:
  !ps f a. Expr_lparamsIn ps (Expr_app f a) =
           (Expr_lparamsIn ps f /\ Expr_lparamsIn ps a)
Proof
  simp[Expr_lparamsIn_def]
QED
