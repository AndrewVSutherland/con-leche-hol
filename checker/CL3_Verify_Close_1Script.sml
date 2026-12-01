Theory CL3_Verify_Close_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Verify_Shift CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.closeN  Verify_Close.lean:24 *)
Definition CL_Expr_closeN_def:
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_fvar idx _) (k:num) =
    CL_Expr_bvar (k + (d - 1 - idx)) /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_bvar i) _ = CL_Expr_bvar i /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_sort u) _ = CL_Expr_sort u /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_const n us) _ = CL_Expr_const n us /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_app f a) (k:num) =
    CL_Expr_app (CL_Expr_closeN d f k) (CL_Expr_closeN d a k) /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_lam ty body) (k:num) =
    CL_Expr_lam (CL_Expr_closeN d ty k) (CL_Expr_closeN d body (k + 1)) /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_forallE ty body) (k:num) =
    CL_Expr_forallE (CL_Expr_closeN d ty k) (CL_Expr_closeN d body (k + 1)) /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_letE ty v b) (k:num) =
    CL_Expr_letE (CL_Expr_closeN d ty k) (CL_Expr_closeN d v k) (CL_Expr_closeN d b (k + 1)) /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_lit l) _ = CL_Expr_lit l /\
  (CL_Expr_closeN : num -> CL_Expr -> num -> CL_Expr) (d:num) (CL_Expr_proj s i e) (k:num) =
    CL_Expr_proj s i (CL_Expr_closeN d e k)
End
(* Lean: ConLeche.Expr.closeN_of_hasFvar  Verify_Close.lean:38 *)
Theorem CL_Expr_closeN_of_hasFvar:
  !(e:CL_Expr) (d:num) (k:num). ~CL_Expr_hasFvar e ==> CL_Expr_closeN d e k = e
Proof
  Induct >> simp [CL_Expr_closeN_def, CL_Expr_hasFvar_def]
QED
(* Lean: ConLeche.Expr.closeN_instantiate1  Verify_Close.lean:44 *)
Theorem CL_Expr_closeN_instantiate1:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded (k + 1) e ==>
    CL_Expr_fvarsBelow d e ==>
    CL_Expr_closeN (d + 1) (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) k = CL_Expr_closeN d e (k + 1)
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  simp [CL_Expr_closeN_def, CL_Expr_instantiate1_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_fvarsBelow_def] >>
  rw [CL_Expr_closeN_def] >> decide_tac
QED
