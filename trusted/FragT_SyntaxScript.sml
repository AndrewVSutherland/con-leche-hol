Theory FragT_Syntax
Ancestors list arithmetic option pair FragT_Level

(* Lean: Fragment.Expr  whitepaper/Fragment/Syntax.lean:29-48 *)
Datatype:
  Expr =
    Expr_bvar num
  | Expr_sort Level
  | Expr_const Name (Level list)
  | Expr_app Expr Expr
  | Expr_lam Expr Expr
  | Expr_pi Expr Expr
  | Expr_letE Expr Expr Expr
End

(* Lean: Fragment.Expr.liftN  whitepaper/Fragment/Syntax.lean:54-63 *)
Definition Expr_liftN_def:
  Expr_liftN (n:num) (Expr_bvar i) (k:num) = Expr_bvar (if i < k then i else i + n) /\
  Expr_liftN n (Expr_sort u) _ = Expr_sort u /\
  Expr_liftN n (Expr_const c ls) _ = Expr_const c ls /\
  Expr_liftN n (Expr_app f a) k = Expr_app (Expr_liftN n f k) (Expr_liftN n a k) /\
  Expr_liftN n (Expr_lam A b) k = Expr_lam (Expr_liftN n A k) (Expr_liftN n b (k + 1)) /\
  Expr_liftN n (Expr_pi A B) k = Expr_pi (Expr_liftN n A k) (Expr_liftN n B (k + 1)) /\
  Expr_liftN n (Expr_letE TT v b) k =
    Expr_letE (Expr_liftN n TT k) (Expr_liftN n v k) (Expr_liftN n b (k + 1))
End

(* Lean: Fragment.Expr.inst  whitepaper/Fragment/Syntax.lean:65-75 *)
Definition Expr_inst_def:
  Expr_inst (Expr_bvar i) a (k:num) =
    (if i < k then Expr_bvar i else if i = k then Expr_liftN k a 0 else Expr_bvar (i - 1)) /\
  Expr_inst (Expr_sort u) _ _ = Expr_sort u /\
  Expr_inst (Expr_const c ls) _ _ = Expr_const c ls /\
  Expr_inst (Expr_app f b) a k = Expr_app (Expr_inst f a k) (Expr_inst b a k) /\
  Expr_inst (Expr_lam A b) a k = Expr_lam (Expr_inst A a k) (Expr_inst b a (k + 1)) /\
  Expr_inst (Expr_pi A B) a k = Expr_pi (Expr_inst A a k) (Expr_inst B a (k + 1)) /\
  Expr_inst (Expr_letE TT v b) a k =
    Expr_letE (Expr_inst TT a k) (Expr_inst v a k) (Expr_inst b a (k + 1))
End

(* Lean: Fragment.Expr.instL  whitepaper/Fragment/Syntax.lean:112-121 *)
Definition Expr_instL_def:
  Expr_instL (ps : Name list) (ls : Level list) (Expr_bvar i) = Expr_bvar i /\
  Expr_instL ps ls (Expr_sort u) = Expr_sort (Level_subst ps ls u) /\
  Expr_instL ps ls (Expr_const c us) = Expr_const c (MAP (Level_subst ps ls) us) /\
  Expr_instL ps ls (Expr_app f a) = Expr_app (Expr_instL ps ls f) (Expr_instL ps ls a) /\
  Expr_instL ps ls (Expr_lam A b) = Expr_lam (Expr_instL ps ls A) (Expr_instL ps ls b) /\
  Expr_instL ps ls (Expr_pi A B) = Expr_pi (Expr_instL ps ls A) (Expr_instL ps ls B) /\
  Expr_instL ps ls (Expr_letE TT v b) =
    Expr_letE (Expr_instL ps ls TT) (Expr_instL ps ls v) (Expr_instL ps ls b)
End

(* Lean: Fragment.Expr.mkAppN  whitepaper/Fragment/Syntax.lean:140-141 *)
Definition Expr_mkAppN_def:
  Expr_mkAppN (f : Expr) (args : Expr list) = FOLDL Expr_app f args
End

(* Lean: Fragment.Expr.piDomains  whitepaper/Fragment/Syntax.lean:151-160 *)
Definition Expr_piDomains_def:
  Expr_piDomains _ [] = SOME [] /\
  Expr_piDomains (Expr_pi A B) (a :: as) =
    OPTION_MAP (\x. A :: x) (Expr_piDomains (Expr_inst B a 0) as) /\
  Expr_piDomains _ (_ :: _) = NONE
End

(* Lean: Fragment.Expr.hasPis  whitepaper/Fragment/Syntax.lean:162-170 *)
Definition Expr_hasPis_def:
  Expr_hasPis _ 0 = T /\
  Expr_hasPis (Expr_pi _ B) (SUC n) = Expr_hasPis B n /\
  Expr_hasPis _ (SUC _) = F
End

(* Lean: Fragment.Expr.instChain  whitepaper/Fragment/Syntax.lean:198-205 *)
Definition Expr_instChain_def:
  Expr_instChain e [] = e /\
  Expr_instChain e (a :: as) = Expr_instChain (Expr_inst e a (LENGTH as)) as
End

(* Lean: Fragment.Expr.instChainAt  whitepaper/Fragment/Syntax.lean:211-216 *)
Definition Expr_instChainAt_def:
  Expr_instChainAt e [] _ = e /\
  Expr_instChainAt e (a :: as) (d:num) = Expr_instChainAt (Expr_inst e a (d + LENGTH as)) as d
End

(* Lean: Fragment.Expr.piResidual  whitepaper/Fragment/Syntax.lean:222-231 *)
Definition Expr_piResidual_def:
  Expr_piResidual TT [] = SOME TT /\
  Expr_piResidual (Expr_pi _ B) (a :: as) = Expr_piResidual (Expr_inst B a 0) as /\
  Expr_piResidual _ (_ :: _) = NONE
End
