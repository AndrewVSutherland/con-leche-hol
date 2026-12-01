Theory CL3_SetTheory_Derive_TypeU_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CL_T3TeleS CL_SetTheory_Derive_TypeU_2 CL3_SetTheory_Derive_TypeU_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mem_strictU_of_strict  SetTheory_Derive_TypeU.lean:225 *)
Theorem CL_SetTheory_mem_strictU_of_strict:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V).
       L.Mem TT (CL_SetTheory_tyU L n) ==> CL_SetTheory_Strict L TT ==> L.Mem TT (CL_SetTheory_strictU L n))
Proof
  rpt strip_tac >> Cases_on `n` >>
  simp [CL_SetTheory_strictU_zero, CL_SetTheory_mem_strictU_pos] >-
    metis_tac [CL_SetTheory_tyU_zero] >>
  metis_tac [CL_SetTheory_mem_tg_of_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.mem_tyU_of_mem_univZero  SetTheory_Derive_TypeU.lean:238 *)
Theorem CL_SetTheory_mem_tyU_of_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_univZero L) ==> L.Mem TT (CL_SetTheory_tyU L n))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `0`, `n`] mp_tac CL_SetTheory_tyU_mono >>
  simp [CL_SetTheory_Subset_def, CL_SetTheory_tyU_zero] >> metis_tac []
QED
