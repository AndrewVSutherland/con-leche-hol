Theory CL3_Verify_Cached_TargetRecC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_Inductives_RecCheck
  CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2 CL3_Verify_Cached_BlockRunC_3
  CL3_Verify_Cached_BlockRunC_4 CL3_Verify_Cached_BlockRunC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.WScoped.default_expr  Verify_Cached_TargetRecC.lean:37 *)
Theorem CL_Cached_WScoped_default_expr:
  !(d:num). CL_Expr_WScoped d CL_instInhabitedExpr
Proof
  simp [CL_instInhabitedExpr_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.getD_WScoped  Verify_Cached_TargetRecC.lean:40 *)
Theorem CL_Cached_getD_WScoped:
  !(d:num) (l:CL_Expr list).
    (!(x:CL_Expr). MEM x l ==> CL_Expr_WScoped d x) ==>
    (!(i:num). CL_Expr_WScoped d (CL_List_getD l i CL_instInhabitedExpr))
Proof
  rpt strip_tac >>
  simp [CL_List_getD_def] >>
  Cases_on `oEL i l` >>
  gvs [CL_Option_getD_def, CL_Cached_WScoped_default_expr, oEL_EQ_EL] >>
  metis_tac [EL_MEM]
QED

(* Lean: ConLeche.Cached.targetHoles_WScoped  Verify_Cached_TargetRecC.lean:47 *)
Theorem CL_Cached_targetHoles_WScoped:
  !(formerTys:CL_Expr list).
    (!(t:CL_Expr). MEM t formerTys ==> CL_Expr_WScoped 0 t) ==>
    (!(base:num) (h:CL_Expr).
       MEM h (CL_targetHoles formerTys base) ==> CL_Expr_WScoped (base + LENGTH formerTys) h)
Proof
  simp [CL_targetHoles_def, MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  rpt strip_tac >>
  gvs [CL_Expr_WScoped_def] >>
  irule CL_Cached_ws_of_ws0 >>
  metis_tac [CL_Cached_getD_WScoped]
QED
