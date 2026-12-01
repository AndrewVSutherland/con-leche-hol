Theory CL3_SetTheory_Core_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Subset.antisymm  SetTheory_Core.lean:151 *)
Theorem CL_SetTheory_Subset_antisymm:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(x:'V) (y:'V). CL_SetTheory_Subset L x y ==> CL_SetTheory_Subset L y x ==> x = y)
Proof
  rw [CL_SetTheory_def, CL_SetTheory_Subset_def] >>
  first_x_assum irule >> metis_tac []
QED
