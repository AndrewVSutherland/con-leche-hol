Theory CL3_Verify_Cached_SimCEff_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Level
  CLT_Kernel_Expr CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isEquivList_cons  Verify_Cached_SimCEff.lean:235 *)
Theorem CL_Cached_isEquivList_cons:
  !(l:CL_Level) (r:CL_Level) (ls:CL_Level list) (rs:CL_Level list).
    CL_Level_isEquivList (l :: ls) (r :: rs) =
      (case CL_Level_isEquiv l r of NONE => NONE | SOME F => SOME F | SOME T => CL_Level_isEquivList ls rs)
Proof
  rpt gen_tac >> simp [Once CL_Level_isEquivList_def] >>
  Cases_on `CL_Level_isEquiv l r` >> simp [] >>
  Cases_on `x` >> simp []
QED
