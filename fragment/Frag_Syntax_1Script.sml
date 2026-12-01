Theory Frag_Syntax_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1

(* Lean: Fragment.instDecidableEqExpr.decEq  Syntax.lean:48 *)
Definition instDecidableEqExpr_decEq_def:
  instDecidableEqExpr_decEq (x : Expr) x_1 = (x = x_1)
End

(* Lean: Fragment.instDecidableEqExpr  Syntax.lean:48 *)
Definition instDecidableEqExpr_def:
  instDecidableEqExpr = instDecidableEqExpr_decEq
End

(* Lean: Fragment.Expr.liftN_app  Syntax.lean:82 *)
Theorem Expr_liftN_app:
  !n k f a. Expr_liftN n (Expr_app f a) k =
    Expr_app (Expr_liftN n f k) (Expr_liftN n a k)
Proof
  simp[Expr_liftN_def]
QED

(* Lean: Fragment.Expr.liftN_lam  Syntax.lean:84 *)
Theorem Expr_liftN_lam:
  !n k A b. Expr_liftN n (Expr_lam A b) k =
    Expr_lam (Expr_liftN n A k) (Expr_liftN n b (k + 1))
Proof
  simp[Expr_liftN_def]
QED

(* Lean: Fragment.Expr.liftN_pi  Syntax.lean:86 *)
Theorem Expr_liftN_pi:
  !n k A B. Expr_liftN n (Expr_pi A B) k =
    Expr_pi (Expr_liftN n A k) (Expr_liftN n B (k + 1))
Proof
  simp[Expr_liftN_def]
QED

(* Lean: Fragment.Expr.liftN_letE  Syntax.lean:88 *)
Theorem Expr_liftN_letE:
  !n k TT v b. Expr_liftN n (Expr_letE TT v b) k =
    Expr_letE (Expr_liftN n TT k) (Expr_liftN n v k) (Expr_liftN n b (k + 1))
Proof
  simp[Expr_liftN_def]
QED

(* Lean: Fragment.Expr.inst_bvar  Syntax.lean:91 *)
Theorem Expr_inst_bvar:
  !a k i. Expr_inst (Expr_bvar i) a k =
    (if i < k then Expr_bvar i else if i = k then Expr_liftN k a 0 else Expr_bvar (i - 1))
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.inst_const  Syntax.lean:95 *)
Theorem Expr_inst_const:
  !a k c ls. Expr_inst (Expr_const c ls) a k = Expr_const c ls
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.inst_app  Syntax.lean:97 *)
Theorem Expr_inst_app:
  !a k f b. Expr_inst (Expr_app f b) a k = Expr_app (Expr_inst f a k) (Expr_inst b a k)
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.inst_lam  Syntax.lean:99 *)
Theorem Expr_inst_lam:
  !a k A b. Expr_inst (Expr_lam A b) a k = Expr_lam (Expr_inst A a k) (Expr_inst b a (k + 1))
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.inst_pi  Syntax.lean:101 *)
Theorem Expr_inst_pi:
  !a k A B. Expr_inst (Expr_pi A B) a k = Expr_pi (Expr_inst A a k) (Expr_inst B a (k + 1))
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.inst_letE  Syntax.lean:103 *)
Theorem Expr_inst_letE:
  !a k TT v b. Expr_inst (Expr_letE TT v b) a k =
    Expr_letE (Expr_inst TT a k) (Expr_inst v a k) (Expr_inst b a (k + 1))
Proof
  simp[Expr_inst_def]
QED

(* Lean: Fragment.Expr.instL_sort  Syntax.lean:125 *)
Theorem Expr_instL_sort:
  !ps ls u. Expr_instL ps ls (Expr_sort u) = Expr_sort (Level_subst ps ls u)
Proof
  simp[Expr_instL_def]
QED

(* Lean: Fragment.Expr.instL_app  Syntax.lean:129 *)
Theorem Expr_instL_app:
  !ps ls f a. Expr_instL ps ls (Expr_app f a) = Expr_app (Expr_instL ps ls f) (Expr_instL ps ls a)
Proof
  simp[Expr_instL_def]
QED

(* Lean: Fragment.Expr.instL_lam  Syntax.lean:131 *)
Theorem Expr_instL_lam:
  !ps ls A b. Expr_instL ps ls (Expr_lam A b) = Expr_lam (Expr_instL ps ls A) (Expr_instL ps ls b)
Proof
  simp[Expr_instL_def]
QED

(* Lean: Fragment.Expr.instL_pi  Syntax.lean:133 *)
Theorem Expr_instL_pi:
  !ps ls A B. Expr_instL ps ls (Expr_pi A B) = Expr_pi (Expr_instL ps ls A) (Expr_instL ps ls B)
Proof
  simp[Expr_instL_def]
QED
