Theory CL3_Verify_Cached_Erase_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Expr_2 CL3_Verify_Cached_Erase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instEquivBEq  Verify_Cached_Erase.lean:94 *)
(* BEq on Expr is `=`; EquivBEq is refl /\ symm /\ trans of it *)
Theorem CL_Expr_instEquivBEq:
  (!(a:CL_Expr). a = a) /\
  (!(a:CL_Expr) (b:CL_Expr). a = b ==> b = a) /\
  (!(a:CL_Expr) (b:CL_Expr) (c:CL_Expr). a = b ==> b = c ==> a = c)
Proof
  simp [] >> rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Expr.instLawfulHashable  Verify_Cached_Erase.lean:102 *)
(* LawfulHashable: hash_eq, BEq is `=`, hash is CL_Expr_hash *)
Theorem CL_Expr_instLawfulHashable:
  !(a:CL_Expr) (b:CL_Expr). a = b ==> CL_Expr_hash a = CL_Expr_hash b
Proof
  simp [] >> rpt strip_tac >> gvs []
QED
