Theory CL3_Verify_Cached_NestPosC_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.HolesOk  Verify_Cached_NestPosC.lean:509 *)
Definition CL_Cached_HolesOk_def:
  (CL_Cached_HolesOk : num -> CL_Expr list -> bool) (d:num) (holes:CL_Expr list) <=>
    !(x:CL_Expr). MEM x holes ==> CL_Expr_WScoped d x /\ (?(i:num) (ty:CL_Expr). x = CL_Expr_fvar i ty)
End

(* Lean: ConLeche.Cached.HolesOk.allWS  Verify_Cached_NestPosC.lean:513 *)
Theorem CL_Cached_HolesOk_allWS:
  !(d:num) (holes:CL_Expr list). CL_Cached_HolesOk d holes ==> CL_Cached_AllWS d holes
Proof
  rw [CL_Cached_HolesOk_def, CL_Cached_AllWS_def] >>
  metis_tac []
QED
