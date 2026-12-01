Theory CL3_Verify_Cached_NestPosC_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_ExprOps CLT_Kernel_ExprOps CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.allWS_take_guard  Verify_Cached_NestPosC.lean:460 *)
Theorem CL_Cached_allWS_take_guard:
  !(dep:num) (D:num) (n:num) (args:CL_Expr list).
    CL_Cached_AllWS dep args ==>
    EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= D) (TAKE n args) ==>
    CL_Cached_AllWS D (TAKE n args)
Proof
  simp [CL_Cached_AllWS_def, EVERY_MEM] >>
  metis_tac [MEM_TAKE, CL_Expr_fvarB_le, CL_WScoped_of_fvarsBelow]
QED
