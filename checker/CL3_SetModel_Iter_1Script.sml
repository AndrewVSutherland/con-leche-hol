Theory CL3_SetModel_Iter_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Core CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Tg CL3_SetModel_TaggedSum_1 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetTheory_Derive_Tg_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.natUnion  SetModel_Iter.lean:22 *)
Definition CL_SetTheory_Tower_natUnion_def:
  (CL_SetTheory_Tower_natUnion : 'V CL_SetTheory_ops -> (num -> 'V) -> 'V) (L:'V CL_SetTheory_ops)
    (f:num -> 'V) =
    L.sUnion (L.image (CL_SetTheory_Tower_natFibre L f) (CL_SetTheory_omega L))
End

(* Lean: ConLeche.SetTheory.Tower.mem_natUnion  SetModel_Iter.lean:27 *)
Theorem CL_SetTheory_Tower_mem_natUnion:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (x:'V). L.Mem x (CL_SetTheory_Tower_natUnion L f) <=> (?(n:num). L.Mem x (f n)))
Proof
  rpt strip_tac >>
  `!z A. L.Mem z (L.sUnion A) <=> ?y. L.Mem y A /\ L.Mem z y` by
    fs [CL_SetTheory_def] >>
  `!G A z. L.Mem z (L.image G A) <=> ?k. L.Mem k A /\ z = G k` by
    fs [CL_SetTheory_def] >>
  asm_simp_tac bool_ss [CL_SetTheory_Tower_natUnion_def] >>
  eq_tac >> rpt strip_tac >> gvs []
  >- (drule_then (qspecl_then [`f`, `k`] mp_tac) CL_SetTheory_Tower_natFibre_of_mem >>
      strip_tac >> gvs [] >> metis_tac []) >>
  qexists_tac `f n` >> simp [] >>
  qexists_tac `CL_SetTheory_vnat L n` >>
  simp [CL_SetTheory_vnat_mem_omega, CL_SetTheory_Tower_natFibre_vnat]
QED

(* Lean: ConLeche.SetTheory.Tower.natUnion_mem_tg_pos  SetModel_Iter.lean:40 *)
Theorem CL_SetTheory_Tower_natUnion_mem_tg_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(f:num -> 'V).
          (!(n:num). L.Mem (f n) (CL_SetTheory_tg L w)) ==>
          L.Mem (CL_SetTheory_Tower_natUnion L f) (CL_SetTheory_tg L w)))
Proof
  gen_tac >> strip_tac >> Cases_on `w` >> simp [ADD1] >> rpt strip_tac >>
  rw [CL_SetTheory_Tower_natUnion_def] >>
  irule CL_IsTGUniverse_famUnion_mem >>
  simp [CL_SetTheory_tg_isTGUniverse, CL_SetTheory_omega_mem_tg_succ] >>
  rpt strip_tac >>
  drule_then (qspecl_then [`f`, `x`] mp_tac) CL_SetTheory_Tower_natFibre_of_mem >>
  simp [] >> metis_tac []
QED
