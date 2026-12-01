Theory CL3_Verify_Resolves_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote CL_Verify_Denote_Lemmas_1 CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Verify_Shift CLT_Verify_Level
  CL_Verify_Abstract_1 CL_Verify_Shift_1 CL3_Verify_Close_1 CL3_Verify_Resolves_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem close_opened_body[local]:
  !body d ty k.
    CL_Expr_looseBVarsBounded (k + 1) body ==>
    CL_Expr_fvarsBelow d body ==>
    CL_Expr_closeN (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) k) k =
    CL_Expr_closeN d body (k + 1)
Proof
  Induct >>
  simp [CL_Expr_closeN_def, CL_Expr_instantiate1_def,
        CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  REPEAT IF_CASES_TAC >> gvs [CL_Expr_closeN_def] >>
  intLib.ARITH_TAC
QED

Theorem resolves_under_binder[local]:
  !env d ty body.
    CL_Expr_fvarsBelow d body /\ CL_Expr_looseBVarsBounded 1 body /\
    (CL_Expr_fvarsBelow (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) ==>
     CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) ==>
     CL_Expr_Resolves env
       (CL_Expr_closeN (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) 0)) ==>
    CL_Expr_Resolves env (CL_Expr_closeN d body 1)
Proof
  rpt strip_tac >>
  qspecl_then [`body`, `d`, `ty`, `0`] mp_tac close_opened_body >>
  qspecl_then [`d`, `ty`, `body`, `0`] mp_tac CL_looseBVarsBounded_instantiate1 >>
  qspecl_then [`d`, `ty`, `body`, `0`] mp_tac CL_Expr_fvarsBelow_instantiate1 >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.resolves_of_denote  Verify_Resolves.lean:149 *)
Theorem CL_resolves_of_denote:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (e:CL_Expr) (ta:CL_Term_Term).
    CL_Verify_denote acval env phi d e = SOME ta ==>
    CL_Expr_fvarsBelow d e ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    CL_Expr_Resolves env (CL_Expr_closeN d e 0)
Proof
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs [CL_Verify_denote_def, CL_Expr_closeN_def, CL_Expr_Resolves_def,
       CL_Expr_looseBVarsBounded_def, CL_Expr_fvarsBelow_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs [] >>
  rpt conj_tac >>
  metis_tac [resolves_under_binder]
QED
