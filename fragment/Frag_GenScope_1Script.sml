Theory Frag_GenScope_1
Libs intLib
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_ScopeOfInfer_1 Frag_Decl_1

(* Lean: Fragment.Expr.CtxClosedAt  GenScope.lean:35 *)
Definition Expr_CtxClosedAt_def:
  Expr_CtxClosedAt k G <=>
    !i A. oEL i G = SOME A ==> Expr_closedAt (k + (LENGTH G - 1 - i)) A
End

(* Lean: Fragment.Expr.CtxClosedAt_nil  GenScope.lean:41 *)
Theorem Expr_CtxClosedAt_nil:
  !k. Expr_CtxClosedAt k []
Proof
  simp[Expr_CtxClosedAt_def, oEL_def]
QED

(* Lean: Fragment.Expr.CtxClosedAt_cons  GenScope.lean:45 *)
Theorem Expr_CtxClosedAt_cons:
  !k A G. Expr_CtxClosedAt k (A::G) <=>
    Expr_closedAt (k + LENGTH G) A /\ Expr_CtxClosedAt k G
Proof
  rw[Expr_CtxClosedAt_def] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (first_x_assum (qspecl_then [`0`, `A`] mp_tac) >> simp[oEL_def])
      >> rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`, `A'`] mp_tac)
      >> simp[oEL_def, SUB_LEFT_SUB, ADD1, ADD_COMM] >> metis_tac[])
  >> rpt strip_tac >> Cases_on `i` >> fs[oEL_def, SUB_LEFT_SUB, ADD1, ADD_COMM]
  >> metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_mkPis_iff  GenScope.lean:69 *)
Theorem Expr_closedAt_mkPis_iff:
  !k G b. Expr_closedAt k (Expr_mkPis G b) <=>
    Expr_CtxClosedAt k G /\ Expr_closedAt (k + LENGTH G) b
Proof
  `!G k b. Expr_closedAt k (Expr_mkPis G b) <=>
    Expr_CtxClosedAt k G /\ Expr_closedAt (k + LENGTH G) b` suffices_by metis_tac[]
  >> Induct >> simp[Expr_mkPis_def, Expr_CtxClosedAt_nil]
  >> simp[Expr_CtxClosedAt_cons, Expr_closedAt_pi, ADD1, GSYM ADD_ASSOC]
  >> metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_mkLams_iff  GenScope.lean:80 *)
Theorem Expr_closedAt_mkLams_iff:
  !k G b. Expr_closedAt k (Expr_mkLams G b) <=>
    Expr_CtxClosedAt k G /\ Expr_closedAt (k + LENGTH G) b
Proof
  `!G k b. Expr_closedAt k (Expr_mkLams G b) <=>
    Expr_CtxClosedAt k G /\ Expr_closedAt (k + LENGTH G) b` suffices_by metis_tac[]
  >> Induct >> simp[Expr_mkLams_def, Expr_CtxClosedAt_nil]
  >> simp[Expr_CtxClosedAt_cons, Expr_closedAt_lam, ADD1, GSYM ADD_ASSOC]
  >> metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_mkLams  GenScope.lean:98 *)
Theorem Expr_closedAt_mkLams:
  !k G b. Expr_CtxClosedAt k G ==> Expr_closedAt (k + LENGTH G) b ==>
    Expr_closedAt k (Expr_mkLams G b)
Proof
  simp[Expr_closedAt_mkLams_iff]
QED

(* Lean: Fragment.Expr.closedAt_varsAt  GenScope.lean:105 *)
Theorem Expr_closedAt_varsAt:
  !k oo n. oo + n <= k ==> !e. MEM e (Expr_varsAt oo n) ==> Expr_closedAt k e
Proof
  rw[Expr_varsAt_def, MEM_MAP, MEM_COUNT_LIST, Expr_closedAt_bvar]
  >> simp[Expr_closedAt_bvar] >> intLib.ARITH_TAC
QED

(* Lean: Fragment.Expr.closedAt_atCtx  GenScope.lean:115 *)
Theorem Expr_closedAt_atCtx:
  !nF k l oo d j e. Expr_closedAt (j + d) e ==>
    Expr_closedAt (j + (nF - k + l) + oo + d) (Expr_atCtx nF k l oo d e)
Proof
  rpt strip_tac >> simp[Expr_atCtx_def]
  >> `j + (nF - k + l) + oo + d = (j + d) + (nF - k + l) + oo` by intLib.ARITH_TAC
  >> pop_assum (fn th => PURE_REWRITE_TAC [th])
  >> irule Expr_closedAt_liftN >> irule Expr_closedAt_liftN >> first_assum ACCEPT_TAC
QED

(* Lean: Fragment.Expr.consts_mkPis  GenScope.lean:126 *)
Theorem Expr_consts_mkPis:
  !G b c. MEM c (Expr_consts (Expr_mkPis G b)) ==>
    MEM c (Expr_consts b) \/ (?A. MEM A G /\ MEM c (Expr_consts A))
Proof
  Induct >> simp[Expr_mkPis_def] >> rpt gen_tac >> strip_tac
  >> first_x_assum (qspecl_then [`Expr_pi h b`, `c`] mp_tac)
  >> simp[Expr_consts_pi, MEM_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.Expr.consts_mkLams  GenScope.lean:141 *)
Theorem Expr_consts_mkLams:
  !G b c. MEM c (Expr_consts (Expr_mkLams G b)) ==>
    MEM c (Expr_consts b) \/ (?A. MEM A G /\ MEM c (Expr_consts A))
Proof
  Induct >> simp[Expr_mkLams_def] >> rpt gen_tac >> strip_tac
  >> first_x_assum (qspecl_then [`Expr_lam h b`, `c`] mp_tac)
  >> simp[Expr_consts_lam, MEM_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.Expr.consts_atCtx  GenScope.lean:156 *)
Theorem Expr_consts_atCtx:
  !nF k l oo d e. Expr_consts (Expr_atCtx nF k l oo d e) = Expr_consts e
Proof
  simp[Expr_atCtx_def, Expr_consts_liftN]
QED

(* Lean: Fragment.Expr.consts_varsAt  GenScope.lean:161 *)
Theorem Expr_consts_varsAt:
  !oo n e. MEM e (Expr_varsAt oo n) ==> Expr_consts e = []
Proof
  rw[Expr_varsAt_def, MEM_MAP] >> simp[Expr_consts_def]
QED

(* Lean: Fragment.Expr.lparamsIn_mkPis  GenScope.lean:168 *)
Theorem Expr_lparamsIn_mkPis:
  !ps G b. (!A. MEM A G ==> Expr_lparamsIn ps A) ==> Expr_lparamsIn ps b ==>
    Expr_lparamsIn ps (Expr_mkPis G b)
Proof
  `!G ps b. (!A. MEM A G ==> Expr_lparamsIn ps A) ==> Expr_lparamsIn ps b ==>
     Expr_lparamsIn ps (Expr_mkPis G b)` suffices_by metis_tac[]
  >> Induct >> simp[Expr_mkPis_def] >> rpt gen_tac >> strip_tac >> strip_tac
  >> first_x_assum (qspecl_then [`ps`, `Expr_pi h b`] mp_tac)
  >> simp[Expr_lparamsIn_pi]
QED

(* Lean: Fragment.Expr.lparamsIn_mkLams  GenScope.lean:180 *)
Theorem Expr_lparamsIn_mkLams:
  !ps G b. (!A. MEM A G ==> Expr_lparamsIn ps A) ==> Expr_lparamsIn ps b ==>
    Expr_lparamsIn ps (Expr_mkLams G b)
Proof
  `!G ps b. (!A. MEM A G ==> Expr_lparamsIn ps A) ==> Expr_lparamsIn ps b ==>
     Expr_lparamsIn ps (Expr_mkLams G b)` suffices_by metis_tac[]
  >> Induct >> simp[Expr_mkLams_def] >> rpt gen_tac >> strip_tac >> strip_tac
  >> first_x_assum (qspecl_then [`ps`, `Expr_lam h b`] mp_tac)
  >> simp[Expr_lparamsIn_lam]
QED

(* Lean: Fragment.Expr.lparamsIn_atCtx  GenScope.lean:192 *)
Theorem Expr_lparamsIn_atCtx:
  !ps nF k l oo d e. Expr_lparamsIn ps (Expr_atCtx nF k l oo d e) = Expr_lparamsIn ps e
Proof
  simp[Expr_atCtx_def, Expr_lparamsIn_liftN]
QED
