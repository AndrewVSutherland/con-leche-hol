Theory CL3_SetModel_Access_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetModel_Access_1 CL3_SetModel_Access_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.AccIter.emptyTup_mem  SetModel_Access.lean:195 *)
Theorem CL_SetTheory_AccIter_emptyTup_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V).
       CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_AccIter_emptyTup L Is))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_AccIter_emptyTup_def] >>
  drule_then irule CL_SetTheory_famOf_mem_famSpace >>
  simp [CL_SetTheory_empty_mem_strictU]
QED
