Theory CL3_SetTheory_Derive_Omega_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Core CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1
  CL3_SetTheory_Derive_Omega_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.omega_subset_univChain_one  SetTheory_Derive_Omega.lean:121 *)
Theorem CL_SetTheory_omega_subset_univChain_one:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_Subset L (CL_SetTheory_omega L) (L.univChain 1)
Proof
  simp [CL_SetTheory_omega_def, CL_SetTheory_sep_subset]
QED

(* Lean: ConLeche.IsTGUniverse.omega_mem  SetTheory_Derive_Omega.lean:123 *)
Theorem CL_IsTGUniverse_omega_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(U:'V). CL_IsTGUniverse L.Mem U ==> L.Mem (L.univChain 1) U ==> L.Mem (CL_SetTheory_omega L) U)
Proof
  metis_tac [CL_IsTGUniverse_mem_of_subset_mem,
             CL_SetTheory_omega_subset_univChain_one]
QED
