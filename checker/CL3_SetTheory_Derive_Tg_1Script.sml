Theory CL3_SetTheory_Derive_Tg_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Core CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg
  CL_SetTheory_Core_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Pt
  CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.omega_mem_tg_succ  SetTheory_Derive_Tg.lean:75 *)
Theorem CL_SetTheory_omega_mem_tg_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_omega L) (CL_SetTheory_tg L (n + 1)))
Proof
  rpt strip_tac >>
  `n + 1 <> 0` by simp [] >>
  metis_tac [CL_IsTGUniverse_omega_mem, CL_SetTheory_tg_isTGUniverse,
             CL_SetTheory_univChain_one_mem_tg_succ]
QED

(* Lean: ConLeche.SetTheory.unitSet_mem_tg  SetTheory_Derive_Tg.lean:83 *)
Theorem CL_SetTheory_unitSet_mem_tg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_tg L n))
Proof
  rpt strip_tac >> Cases_on `n`
  >- simp [CL_SetTheory_tg_def, CL_SetTheory_mem_univZero,
           CL_SetTheory_Subset_refl] >>
  simp [ADD1] >>
  `n' + 1 <> 0` by simp [] >>
  metis_tac [CL_IsTGUniverse_unitSet_mem, CL_SetTheory_tg_isTGUniverse,
             CL_SetTheory_univChain_one_mem_tg_succ]
QED
