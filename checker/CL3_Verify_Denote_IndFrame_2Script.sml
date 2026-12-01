Theory CL3_Verify_Denote_IndFrame_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CL_Kernel_ExprOps_1
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name CL_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.instPisAt_bounded  Verify_Denote_IndFrame.lean:138 *)
Theorem CL_Verify_instPisAt_bounded:
  !(sp:CL_Expr list) (ty:CL_Expr) (ds:CL_Expr list) (rs:CL_Expr).
    CL_Expr_instPisAt sp ty = SOME (ds, rs) ==>
    CL_Expr_looseBVarsBounded 0 ty ==>
    (!(a:CL_Expr). MEM a sp ==> CL_Expr_looseBVarsBounded 0 a) ==>
    (!(x:CL_Expr). MEM x ds ==> CL_Expr_looseBVarsBounded 0 x) /\ CL_Expr_looseBVarsBounded 0 rs
Proof
  Induct_on `sp` >- simp [CL_Expr_instPisAt_def] >>
  rpt gen_tac >> Cases_on `ty` >> simp [CL_Expr_instPisAt_def] >>
  rename1 `CL_Expr_instPisAt sp (CL_Expr_instantiate1 body a 0)` >>
  Cases_on `CL_Expr_instPisAt sp (CL_Expr_instantiate1 body a 0)` >>
  fs [] >> PairCases_on `x` >>
  simp [CL_Expr_looseBVarsBounded_def] >> rpt strip_tac >> gvs [] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body a 0)` by
    (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp []) >>
  metis_tac []
QED
