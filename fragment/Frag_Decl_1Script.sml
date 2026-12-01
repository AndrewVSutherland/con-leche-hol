Theory Frag_Decl_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_ScopeOfInfer_1

(* Lean: Fragment.Expr.mkPis_cons  Decl.lean:81 *)
Theorem Expr_mkPis_cons:
  !A Gamma b. Expr_mkPis (A :: Gamma) b = Expr_mkPis Gamma (Expr_pi A b)
Proof
  simp[Expr_mkPis_def]
QED

(* Lean: Fragment.Expr.mkLams_cons  Decl.lean:84 *)
Theorem Expr_mkLams_cons:
  !A Gamma b. Expr_mkLams (A :: Gamma) b = Expr_mkLams Gamma (Expr_lam A b)
Proof
  simp[Expr_mkLams_def]
QED

(* Lean: Fragment.Expr.mkPis_append  Decl.lean:87 *)
Theorem Expr_mkPis_append:
  !Gamma Delta b. Expr_mkPis (Gamma ++ Delta) b = Expr_mkPis Delta (Expr_mkPis Gamma b)
Proof
  Induct_on `Gamma` >> simp[Expr_mkPis_def]
QED

(* Lean: Fragment.Expr.liftCtx_cons  Decl.lean:111 *)
Theorem Expr_liftCtx_cons:
  !f A Gamma. Expr_liftCtx f (A :: Gamma) = f (LENGTH Gamma) A :: Expr_liftCtx f Gamma
Proof
  simp[Expr_liftCtx_def]
QED

(* Lean: Fragment.Expr.length_liftCtx  Decl.lean:114 *)
Theorem Expr_length_liftCtx:
  !f Gamma. LENGTH (Expr_liftCtx f Gamma) = LENGTH Gamma
Proof
  gen_tac >> Induct_on `Gamma` >> simp[Expr_liftCtx_def]
QED

(* Lean: Fragment.IndSpec.qv  Decl.lean:147 *)
Definition IndSpec_qv_def:
  IndSpec_qv SS phi <=> Level_eval phi (IndSpec_ell SS) = 0
End

(* Lean: Fragment.IndSpec.length_fieldCtx  Decl.lean:195 *)
Theorem IndSpec_length_fieldCtx:
  !SS fs. LENGTH (IndSpec_fieldCtx SS fs) = LENGTH fs
Proof
  gen_tac >> Induct_on `fs` >> simp[IndSpec_fieldCtx_def]
QED

(* Lean: Fragment.IndSpec.length_classFields  Decl.lean:374 *)
Theorem IndSpec_length_classFields:
  !SS N fs. LENGTH (IndSpec_classFields SS N fs) = LENGTH fs
Proof
  gen_tac >> gen_tac >> Induct_on `fs` >> simp[IndSpec_classFields_def]
QED

(* Lean: Fragment.IndSpec.classFields_getElem?  Decl.lean:378 *)
Theorem IndSpec_classFields_getElemQ:
  !SS N fs i. oEL i (IndSpec_classFields SS N fs) =
    OPTION_MAP (\f. IndSpec_classField SS N (LENGTH fs - 1 - i) f) (oEL i fs)
Proof
  gen_tac >> gen_tac >> Induct_on `fs` >- simp[IndSpec_classFields_def, oEL_def] >>
  rpt gen_tac >> Cases_on `i` >>
  simp[IndSpec_classFields_def, oEL_def, SUC_SUB1] >>
  `LENGTH fs - SUC n = LENGTH fs - 1 - n` by decide_tac >> simp[]
QED

(* Lean: Fragment.DefOk.type_scoped  Decl.lean:620 *)
Theorem DefOk_type_scoped:
  !lo env c ci. LevelOracle lo ==> DefOk lo env c ci ==>
    Expr_Scoped env ci.lparams 0 ci.type
Proof
  rw[DefOk_def, Expr_Scoped_def] >>
  metis_tac[REWRITE_RULE [LENGTH] (Q.SPEC `[]` (Q.SPEC `env` (Q.SPEC `lo` Infer_closedAt))), Infer_consts]
QED

(* Lean: Fragment.DefOk.value_scoped  Decl.lean:628 *)
Theorem DefOk_value_scoped:
  !lo env c ci. LevelOracle lo ==> DefOk lo env c ci ==>
    !v. ci.kind = ConstKind_defn v ==> Expr_Scoped env ci.lparams 0 v
Proof
  rw[DefOk_def, Expr_Scoped_def] >> gvs[] >>
  metis_tac[REWRITE_RULE [LENGTH] (Q.SPEC `[]` (Q.SPEC `env` (Q.SPEC `lo` Infer_closedAt))), Infer_consts]
QED
