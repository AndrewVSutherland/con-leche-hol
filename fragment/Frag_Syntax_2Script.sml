Theory Frag_Syntax_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Syntax_1

(* Lean: Fragment.Expr.instL_letE  Syntax.lean:135 *)
Theorem Expr_instL_letE:
  !ps ls TT v b. Expr_instL ps ls (Expr_letE TT v b) =
    Expr_letE (Expr_instL ps ls TT) (Expr_instL ps ls v) (Expr_instL ps ls b)
Proof
  simp[Expr_instL_def]
QED

(* Lean: Fragment.Expr.mkAppN_cons  Syntax.lean:144 *)
Theorem Expr_mkAppN_cons:
  !f a args. Expr_mkAppN f (a :: args) = Expr_mkAppN (Expr_app f a) args
Proof
  simp[Expr_mkAppN_def, FOLDL]
QED

(* Lean: Fragment.Expr.mkAppN_append  Syntax.lean:147 *)
Theorem Expr_mkAppN_append:
  !f xs bs. Expr_mkAppN f (xs ++ bs) = Expr_mkAppN (Expr_mkAppN f xs) bs
Proof
  simp[Expr_mkAppN_def, FOLDL_APPEND]
QED

(* Lean: Fragment.Expr.hasPis_zero  Syntax.lean:172 *)
Theorem Expr_hasPis_zero:
  !e. Expr_hasPis e 0
Proof
  Cases >> simp[Expr_hasPis_def]
QED

(* Lean: Fragment.Expr.hasPis_instL  Syntax.lean:176 *)
Theorem Expr_hasPis_instL:
  !ps ls e n. Expr_hasPis (Expr_instL ps ls e) n = Expr_hasPis e n
Proof
  Induct_on `n` >> simp[Expr_hasPis_zero] >>
  rpt gen_tac >> Cases_on `e` >> simp[Expr_hasPis_def, Expr_instL_def]
QED

(* Lean: Fragment.Expr.hasPis_inst  Syntax.lean:187 *)
Theorem Expr_hasPis_inst:
  !a e k n. Expr_hasPis e n ==> Expr_hasPis (Expr_inst e a k) n
Proof
  Induct_on `n` >> simp[Expr_hasPis_zero] >>
  rpt gen_tac >> Cases_on `e` >> simp[Expr_hasPis_def, Expr_inst_def]
QED

(* Lean: Fragment.Expr.instChain_cons  Syntax.lean:208 *)
Theorem Expr_instChain_cons:
  !e a xs. Expr_instChain e (a :: xs) = Expr_instChain (Expr_inst e a (LENGTH xs)) xs
Proof
  simp[Expr_instChain_def]
QED

(* Lean: Fragment.Expr.instChainAt_cons  Syntax.lean:219 *)
Theorem Expr_instChainAt_cons:
  !e a xs d. Expr_instChainAt e (a :: xs) d = Expr_instChainAt (Expr_inst e a (d + LENGTH xs)) xs d
Proof
  simp[Expr_instChainAt_def]
QED

(* Lean: Fragment.Expr.piResidual_pi_cons  Syntax.lean:234 *)
Theorem Expr_piResidual_pi_cons:
  !A B a xs. Expr_piResidual (Expr_pi A B) (a :: xs) = Expr_piResidual (Expr_inst B a 0) xs
Proof
  simp[Expr_piResidual_def]
QED

(* Lean: Fragment.Expr.length_of_piDomains  Syntax.lean:237 *)
Theorem Expr_length_of_piDomains:
  !TT args doms. Expr_piDomains TT args = SOME doms ==> LENGTH doms = LENGTH args
Proof
  Induct_on `args` >> rpt gen_tac >> Cases_on `TT` >>
  simp[Expr_piDomains_def, AllCaseEqs()] >> strip_tac >> gvs[] >> metis_tac[]
QED
