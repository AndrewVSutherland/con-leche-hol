Theory Frag_Hygiene_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_WellDenoted_1
  Frag_Hygiene_1
Libs intLib

(* Lean: Fragment.Expr.lparamsIn_lam  Hygiene.lean:108 *)
Theorem Expr_lparamsIn_lam:
  !ps A b. Expr_lparamsIn ps (Expr_lam A b) =
           (Expr_lparamsIn ps A /\ Expr_lparamsIn ps b)
Proof
  simp[Expr_lparamsIn_def]
QED

(* Lean: Fragment.Expr.lparamsIn_pi  Hygiene.lean:110 *)
Theorem Expr_lparamsIn_pi:
  !ps A B. Expr_lparamsIn ps (Expr_pi A B) =
           (Expr_lparamsIn ps A /\ Expr_lparamsIn ps B)
Proof
  simp[Expr_lparamsIn_def]
QED

(* Lean: Fragment.Expr.closedAt_mono  Hygiene.lean:133 *)
Theorem Expr_closedAt_mono:
  !j k. j <= k ==> !e. Expr_closedAt j e ==> Expr_closedAt k e
Proof
  sg `!e j k. j <= k ==> Expr_closedAt j e ==> Expr_closedAt k e`
  >- (Induct >> simp[Expr_closedAt_def, GSYM ADD1] >>
      metis_tac[LESS_LESS_EQ_TRANS, LESS_EQ_MONO]) >>
  metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_liftN  Hygiene.lean:155 *)
Theorem Expr_closedAt_liftN:
  !n e k j. Expr_closedAt j e ==> Expr_closedAt (j + n) (Expr_liftN n e k)
Proof
  gen_tac >> Induct >> simp[Expr_closedAt_def, Expr_liftN_def] >>
  rpt strip_tac >>
  `j + (n + 1) = (j + 1) + n` by intLib.ARITH_TAC >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >> metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_instL  Hygiene.lean:183 *)
Theorem Expr_closedAt_instL:
  !ps ls k e. Expr_closedAt k (Expr_instL ps ls e) = Expr_closedAt k e
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  simp[Expr_closedAt_def, Expr_instL_def]
QED

(* Lean: Fragment.Expr.consts_liftN  Hygiene.lean:194 *)
Theorem Expr_consts_liftN:
  !n k e. Expr_consts (Expr_liftN n e k) = Expr_consts e
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  simp[Expr_consts_def, Expr_liftN_def]
QED

(* Lean: Fragment.Expr.consts_instL  Hygiene.lean:207 *)
Theorem Expr_consts_instL:
  !ps ls e. Expr_consts (Expr_instL ps ls e) = Expr_consts e
Proof
  rpt gen_tac >> Induct_on `e` >> simp[Expr_consts_def, Expr_instL_def]
QED

(* Lean: Fragment.Expr.consts_inst  Hygiene.lean:218 *)
Theorem Expr_consts_inst:
  !a e k c. MEM c (Expr_consts (Expr_inst e a k)) ==>
            MEM c (Expr_consts e) \/ MEM c (Expr_consts a)
Proof
  gen_tac >> Induct >> simp[Expr_consts_def, Expr_inst_def, MEM_APPEND] >>
  rw[Expr_consts_def, Expr_consts_liftN] >> metis_tac[]
QED

(* Lean: Fragment.Expr.consts_of_inst  Hygiene.lean:278 *)
Theorem Expr_consts_of_inst:
  !a e k c. MEM c (Expr_consts e) ==> MEM c (Expr_consts (Expr_inst e a k))
Proof
  gen_tac >> Induct >> simp[Expr_consts_def, Expr_inst_def, MEM_APPEND] >>
  metis_tac[]
QED

(* Lean: Fragment.Expr.closedAt_of_inst  Hygiene.lean:298 *)
Theorem Expr_closedAt_of_inst:
  !a e k n. k <= n ==> Expr_closedAt n (Expr_inst e a k) ==> Expr_closedAt (n + 1) e
Proof
  gen_tac >> Induct >> simp[Expr_closedAt_def, Expr_inst_def, GSYM ADD1] >-
    (rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[Expr_closedAt_def] >>
     TRY IF_CASES_TAC >> simp[Expr_closedAt_def] >> rw[] >> intLib.ARITH_TAC) >>
  fs[GSYM ADD1] >> metis_tac[LESS_EQ_MONO]
QED

(* Lean: Fragment.Expr.lparamsIn_liftN  Hygiene.lean:328 *)
Theorem Expr_lparamsIn_liftN:
  !ps n k e. Expr_lparamsIn ps (Expr_liftN n e k) = Expr_lparamsIn ps e
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  simp[Expr_lparamsIn_def, Expr_liftN_def]
QED

(* Lean: Fragment.Expr.closedAt_mkAppN  Hygiene.lean:393 *)
Theorem Expr_closedAt_mkAppN:
  !k f args. Expr_closedAt k f ==>
             (!a. MEM a args ==> Expr_closedAt k a) ==>
             Expr_closedAt k (Expr_mkAppN f args)
Proof
  REWRITE_TAC[Expr_mkAppN_def] >>
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >>
  simp[Expr_closedAt_def] >> metis_tac[]
QED

(* Lean: Fragment.Expr.consts_mkAppN  Hygiene.lean:404 *)
Theorem Expr_consts_mkAppN:
  !f args. Expr_consts (Expr_mkAppN f args) =
           Expr_consts f ++ FLAT (MAP Expr_consts args)
Proof
  REWRITE_TAC[Expr_mkAppN_def] >>
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `args` >>
  simp[Expr_consts_def, APPEND_ASSOC]
QED
