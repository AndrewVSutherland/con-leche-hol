Theory CL3_Verify_Cached_BlockOverlay_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CL_Kernel_Name_1 CL3_Verify_Cached_BlockOverlay_1
  CL3_Verify_Cached_BlockOverlay_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.bnd_insert  Verify_Cached_BlockOverlay.lean:64 *)
Theorem CL_Cached_bnd_insert:
  !(idx:(CL_Name |-> CL_ConstantInfo)) (base:CL_FBase) (ci:CL_ConstantInfo) (n:CL_Name).
    CL_Cached_bnd (idx |+ (CL_ConstantInfo_name ci, ci)) base n =
      (if CL_ConstantInfo_name ci = n then SOME ci else CL_Cached_bnd idx base n)
Proof
  rw [CL_Cached_bnd_def, FLOOKUP_UPDATE]
QED
