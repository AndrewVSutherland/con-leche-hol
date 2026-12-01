Theory FragT_Scope
Ancestors list arithmetic FragT_Syntax

(* Lean: Fragment.Level.paramsIn  whitepaper/Fragment/Scope.lean:24-30 *)
Definition Level_paramsIn_def:
  Level_paramsIn (ps : Name list) Level_zero = T /\
  Level_paramsIn ps (Level_succ l) = Level_paramsIn ps l /\
  Level_paramsIn ps (Level_max a b) = (Level_paramsIn ps a /\ Level_paramsIn ps b) /\
  Level_paramsIn ps (Level_imax a b) = (Level_paramsIn ps a /\ Level_paramsIn ps b) /\
  Level_paramsIn ps (Level_param n) = MEM n ps
End

(* Lean: Fragment.Expr.closedAt  whitepaper/Fragment/Scope.lean:36-45 *)
Definition Expr_closedAt_def:
  Expr_closedAt (k:num) (Expr_bvar i) = (i < k) /\
  Expr_closedAt k (Expr_sort _) = T /\
  Expr_closedAt k (Expr_const _ _) = T /\
  Expr_closedAt k (Expr_app f a) = (Expr_closedAt k f /\ Expr_closedAt k a) /\
  Expr_closedAt k (Expr_lam A b) = (Expr_closedAt k A /\ Expr_closedAt (k + 1) b) /\
  Expr_closedAt k (Expr_pi A B) = (Expr_closedAt k A /\ Expr_closedAt (k + 1) B) /\
  Expr_closedAt k (Expr_letE TT v b) =
    (Expr_closedAt k TT /\ Expr_closedAt k v /\ Expr_closedAt (k + 1) b)
End

(* Lean: Fragment.Expr.consts  whitepaper/Fragment/Scope.lean:47-55 *)
Definition Expr_consts_def:
  Expr_consts (Expr_bvar _) = [] /\
  Expr_consts (Expr_sort _) = [] /\
  Expr_consts (Expr_const c _) = [c] /\
  Expr_consts (Expr_app f a) = Expr_consts f ++ Expr_consts a /\
  Expr_consts (Expr_lam A b) = Expr_consts A ++ Expr_consts b /\
  Expr_consts (Expr_pi A B) = Expr_consts A ++ Expr_consts B /\
  Expr_consts (Expr_letE TT v b) = Expr_consts TT ++ Expr_consts v ++ Expr_consts b
End

(* Lean: Fragment.Expr.lparamsIn  whitepaper/Fragment/Scope.lean:57-66 *)
Definition Expr_lparamsIn_def:
  Expr_lparamsIn (ps : Name list) (Expr_bvar _) = T /\
  Expr_lparamsIn ps (Expr_sort u) = Level_paramsIn ps u /\
  Expr_lparamsIn ps (Expr_const _ ls) = EVERY (\x. Level_paramsIn ps x) ls /\
  Expr_lparamsIn ps (Expr_app f a) = (Expr_lparamsIn ps f /\ Expr_lparamsIn ps a) /\
  Expr_lparamsIn ps (Expr_lam A b) = (Expr_lparamsIn ps A /\ Expr_lparamsIn ps b) /\
  Expr_lparamsIn ps (Expr_pi A B) = (Expr_lparamsIn ps A /\ Expr_lparamsIn ps B) /\
  Expr_lparamsIn ps (Expr_letE TT v b) =
    (Expr_lparamsIn ps TT /\ Expr_lparamsIn ps v /\ Expr_lparamsIn ps b)
End

(* Lean: Fragment.Expr.usesVar  whitepaper/Fragment/Scope.lean:68-77 *)
Definition Expr_usesVar_def:
  Expr_usesVar (i:num) (Expr_bvar j) = (j = i) /\
  Expr_usesVar i (Expr_sort _) = F /\
  Expr_usesVar i (Expr_const _ _) = F /\
  Expr_usesVar i (Expr_app f a) = (Expr_usesVar i f \/ Expr_usesVar i a) /\
  Expr_usesVar i (Expr_lam A b) = (Expr_usesVar i A \/ Expr_usesVar (i + 1) b) /\
  Expr_usesVar i (Expr_pi A B) = (Expr_usesVar i A \/ Expr_usesVar (i + 1) B) /\
  Expr_usesVar i (Expr_letE TT v b) =
    (Expr_usesVar i TT \/ Expr_usesVar i v \/ Expr_usesVar (i + 1) b)
End
