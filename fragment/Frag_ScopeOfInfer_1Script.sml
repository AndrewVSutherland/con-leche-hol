Theory Frag_ScopeOfInfer_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3

(* Keep only the Infer component of the mutual rule induction. *)
fun infer_induction pred =
  Q.SPECL [`lo`, `env`, `\G e ty. T`, `\G e ty. T`, `\G e ty. T`,
            `\G ty a b. T`, pred] Red_ind
  |> SIMP_RULE (srw_ss()) [];

(* Lean: Fragment.Infer.closedAt  ScopeOfInfer.lean:34 *)
Theorem Infer_closedAt:
  !lo env Gamma e TT.
    LevelOracle lo /\ Infer lo env Gamma e TT ==>
    Expr_closedAt (LENGTH Gamma) e
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (infer_induction `\G e ty. Expr_closedAt (LENGTH G) e`) >>
  impl_tac
  >- (simp[Expr_closedAt_def, oEL_EQ_EL, ADD1] >>
      metis_tac[Expr_closedAt_of_inst, ZERO_LESS_EQ]) >>
  disch_then drule >> simp[]
QED

(* Lean: Fragment.Infer.consts  ScopeOfInfer.lean:58 *)
Theorem Infer_consts:
  !lo env Gamma e TT.
    LevelOracle lo /\ Infer lo env Gamma e TT ==>
    !c. MEM c (Expr_consts e) ==> IS_SOME (Env_findQ env c)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (infer_induction
    `\G e ty. !c. MEM c (Expr_consts e) ==> IS_SOME (Env_findQ env c)`) >>
  impl_tac
  >- (simp[Expr_consts_def, MEM_APPEND] >>
      rpt strip_tac >> fs[] >> metis_tac[Expr_consts_of_inst]) >>
  disch_then drule >> simp[]
QED
