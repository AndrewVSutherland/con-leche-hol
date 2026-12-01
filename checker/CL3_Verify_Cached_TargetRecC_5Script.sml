Theory CL3_Verify_Cached_TargetRecC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT3_Kernel_Inductives_RecCheck CLT_Verify_Shift CL3_Verify_Cached_TargetRecC_1
  CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.TargetMajScoped  Verify_Cached_TargetRecC.lean:213 *)
Definition CL_Cached_TargetMajScoped_def:
  (CL_Cached_TargetMajScoped : CL_TargetMajor -> bool) (M:CL_TargetMajor) <=>
    (!(x:CL_Expr). MEM x M.pfvs ==> CL_Expr_WScoped (LENGTH M.pfvs) x) /\
    (!(x:CL_Expr). MEM x M.ds ==> CL_Expr_WScoped (LENGTH M.pfvs) x)
End

(* Lean: ConLeche.Cached.TargetMajScoped.getD  Verify_Cached_TargetRecC.lean:218 *)
Theorem CL_Cached_TargetMajScoped_getD:
  !(l:CL_TargetMajor list).
    (!(M:CL_TargetMajor). MEM M l ==> CL_Cached_TargetMajScoped M) ==>
    (!(i:num). CL_Cached_TargetMajScoped (CL_List_getD l i CL_instInhabitedTargetMajor))
Proof
  rpt strip_tac >>
  simp [CL_List_getD_def, oEL_THM] >>
  IF_CASES_TAC >> simp [CL_Option_getD_def] >-
    metis_tac [EL_MEM] >>
  simp [CL_Cached_TargetMajScoped_def, CL_instInhabitedTargetMajor_def]
QED
