Theory CL3_Verify_Cached_Erase_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Kernel_Expr_2 CL3_Verify_Cached_Erase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.beq_iff  Verify_Cached_Erase.lean:107 *)
Theorem CL_Expr_beq_iff:
  !(a:CL_Expr) (b:CL_Expr). a = b <=> a = b
Proof
  simp []
QED
