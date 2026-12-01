Theory CL3_Verify_Cached_Grind_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.relEC_inv  Verify_Cached_Grind.lean:486 *)
Theorem CL_Cached_relEC_inv:
  !(d:num) (v':CL_Expr) (v:CL_Expr). CL_Cached_RelEC d v' v ==> v' = v /\ CL_Expr_WScoped d v'
Proof
  rw [CL_Cached_RelEC_def, CL_Cached_RelC_def]
QED

(* Lean: ConLeche.Cached.relEC_diag  Verify_Cached_Grind.lean:489 *)
Theorem CL_Cached_relEC_diag:
  !(d:num) (v:CL_Expr). CL_Expr_WScoped d v ==> CL_Cached_RelEC d v v
Proof
  rw [CL_Cached_RelEC_def, CL_Cached_RelC_def]
QED
