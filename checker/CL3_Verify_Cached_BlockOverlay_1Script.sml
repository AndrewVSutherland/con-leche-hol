Theory CL3_Verify_Cached_BlockOverlay_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CL3_Kernel_FEnv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.bnd  Verify_Cached_BlockOverlay.lean:37 *)
Definition CL_Cached_bnd_def:
  (CL_Cached_bnd : (CL_Name |-> CL_ConstantInfo) -> CL_FBase -> CL_Name -> CL_ConstantInfo option)
    (idx:(CL_Name |-> CL_ConstantInfo))
    (base:CL_FBase)
    (n:CL_Name) =
    case FLOOKUP idx n of SOME (ci:CL_ConstantInfo) => SOME ci | NONE => CL_FBase_findQ base n
End

(* Lean: ConLeche.Cached.find?_of_ovl_nil  Verify_Cached_BlockOverlay.lean:44 *)
Theorem CL_Cached_findQ_of_ovl_nil:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> fe.ovl = [] ==> (!(n:CL_Name). CL_FEnv_findQ fe n = CL_Cached_bnd fe.idx fe.base n)
Proof
  rpt strip_tac >>
  simp [CL_FEnv_findQ_def, CL_findIn_def, CL_Cached_bnd_def, CL_lookupIn_def] >>
  IF_CASES_TAC >> fs [FLOOKUP_EMPTY]
QED
