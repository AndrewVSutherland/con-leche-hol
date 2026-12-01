Theory CL3_SetTheory_Derive_Universe_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Core CL_SetTheory_Derive_Universe_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.IsTGUniverse.binUnion_mem  SetTheory_Derive_Universe.lean:136 *)
Theorem CL_IsTGUniverse_binUnion_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(U:'V).
       CL_IsTGUniverse L.Mem U ==>
       (!(a:'V) (b:'V) (y:'V).
          L.Mem y U ==> L.Mem a U ==> L.Mem b U ==> L.Mem (CL_SetTheory_binUnion L a b) U))
Proof
  rw [CL_SetTheory_binUnion_def] >>
  metis_tac [CL_IsTGUniverse_sUnion_mem, CL_IsTGUniverse_upair_mem]
QED
