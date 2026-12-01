Theory CL3_Rules_Derived_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Rules_Rel CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Level CL3_Rules_Derived_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.DefEq.constSpine  Rules_Derived.lean:149 *)
Theorem CL_Rules_DefEq_constSpine:
  !(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (n:CL_Name) (us:CL_Level list) (us':CL_Level list).
    CL_Expr_getAppFn a = CL_Expr_const n us ==>
    CL_Expr_getAppFn b = CL_Expr_const n us' ==>
    CL_Level_isEquivList us us' = SOME T ==>
    CL_Rules_DefEqList env d (CL_Expr_getAppArgs a) (CL_Expr_getAppArgs b) ==>
    CL_Rules_DefEq env d a b
Proof
  rpt strip_tac >> irule CL_Rules_DefEq_spine >>
  simp [CL_Rules_DefEq_const]
QED

(* Lean: ConLeche.Rules.DefEq.structEtaR  Rules_Derived.lean:160 *)
Theorem CL_Rules_DefEq_structEtaR:
  !(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr). CL_Rules_DefEq env d b a ==> CL_Rules_DefEq env d a b
Proof
  metis_tac [CL_Rules_DefEq_symm]
QED
