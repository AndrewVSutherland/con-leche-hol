Theory Frag_GenScope_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_ScopeOfInfer_1 Frag_Decl_1 Frag_GenScope_1

(* Lean: Fragment.Expr.lparamsIn_varsAt  GenScope.lean:198 *)
Theorem Expr_lparamsIn_varsAt:
  !ps oo n e. MEM e (Expr_varsAt oo n) ==> Expr_lparamsIn ps e
Proof
  rw[Expr_varsAt_def, MEM_MAP] >> simp[Expr_lparamsIn_def]
QED

(* Lean: Fragment.Expr.liftCtx_getElem?  GenScope.lean:206 *)
Theorem Expr_liftCtx_getElemQ:
  !f G i. oEL i (Expr_liftCtx f G) = OPTION_MAP (f (LENGTH G - 1 - i)) (oEL i G)
Proof
  gen_tac >> Induct_on `G` >- simp[Expr_liftCtx_def, oEL_def] >>
  gen_tac >> Cases_on `i` >>
  simp[Expr_liftCtx_def, oEL_def, GSYM SUB_PLUS, ADD1, ADD_COMM]
QED

(* Lean: Fragment.Expr.mem_liftCtx  GenScope.lean:217 *)
Theorem Expr_mem_liftCtx:
  !f G A'. MEM A' (Expr_liftCtx f G) ==>
    ?i A. oEL i G = SOME A /\ A' = f (LENGTH G - 1 - i) A
Proof
  rpt strip_tac >>
  `?i. oEL i (Expr_liftCtx f G) = SOME A'` by
    metis_tac[MEM_EL, oEL_EQ_EL] >>
  fs[Expr_liftCtx_getElemQ, OPTION_MAP_EQ_SOME] >> metis_tac[]
QED
