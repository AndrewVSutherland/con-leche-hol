Theory CL3_Verify_Cached_PureRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT3_Kernel_Install CLT3_Kernel_Inductives_BlockInstall
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.blockConstants_rec  Verify_Cached_PureRun.lean:444 *)
Theorem CL_Cached_blockConstants_rec:
  !(p:CL_BlockShape) (ci:CL_ConstantInfo).
    MEM ci (CL_blockConstants p) ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       ci = CL_ConstantInfo_recInfo cv mI rP isK rules ==> MEM ci (CL_blockRecs p p.recs))
Proof
  rw [CL_blockConstants_def, MEM_APPEND] >>
  gvs [CL_blockFormers_def, CL_blockCtors_def, MEM_FLAT, MEM_MAP,
       pairTheory.ELIM_UNCURRY, CL_ConstantInfo_distinct]
QED
