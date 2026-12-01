Theory CL3_SetTheory_Derive_Lfp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Universe_1 CLT_SetTheory_Derive_Pt CL_SetTheory_Core_1
  CLT_SetTheory_Core CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.tg_mem_of_subset_mem  SetTheory_Derive_Lfp.lean:28 *)
Theorem CL_SetTheory_tg_mem_of_subset_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (y:'V) (z:'V).
       L.Mem y (CL_SetTheory_tg L w) ==> CL_SetTheory_Subset L z y ==> L.Mem z (CL_SetTheory_tg L w))
Proof
  gen_tac >> strip_tac >> Cases_on `w`
  >- (simp [CL_SetTheory_tg_zero, CL_SetTheory_mem_univZero] >>
      metis_tac [CL_SetTheory_Subset_trans])
  >> rpt strip_tac
  >> `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L (SUC n))` by
       simp [CL_SetTheory_tg_isTGUniverse]
  >> metis_tac [CL_IsTGUniverse_mem_of_subset_mem]
QED
