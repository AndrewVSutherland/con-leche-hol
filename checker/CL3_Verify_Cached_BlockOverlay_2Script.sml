Theory CL3_Verify_Cached_BlockOverlay_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CL3_Kernel_FEnv_1 CL3_Verify_Cached_BlockOverlay_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.find?_overlay_bnd  Verify_Cached_BlockOverlay.lean:50 *)
(* The Lean proof destructures fe and uses its proof fields: CL_FEnv_ok fe added (guide). Option.or a b = case a of SOME => a | NONE => b *)
Theorem CL_Cached_findQ_overlay_bnd:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(new:CL_ConstantInfo list) (n:CL_Name).
       CL_FEnv_findQ (CL_FEnv_overlay fe new) n =
         (case FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) new of
            SOME (ci:CL_ConstantInfo) => SOME ci
          | NONE => CL_Cached_bnd fe.idx fe.base n))
Proof
  rpt strip_tac >>
  Cases_on `new` >> Cases_on `fe.idx = FEMPTY` >>
  simp [CL_FEnv_overlay_def, CL_FEnv_findQ_def, CL_FEnv_ofParts_def,
        CL_findIn_def, CL_lookupIn_def, CL_Cached_bnd_def, FLOOKUP_EMPTY,
        FIND_thm]
QED
