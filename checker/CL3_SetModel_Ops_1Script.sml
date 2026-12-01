Theory CL3_SetModel_Ops_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetModel_Ops_1 CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs
  CLT_SetModel_Ops CLT_SetTheory_Core CL_SetTheory_Derive_Graphs_2 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_TypeU_1
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Empty CL3_SetTheory_Derive_Univ_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.lamR_mem  SetModel_Ops.lean:82 *)
Theorem CL_SetModel_lamR_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V) (FF:'V -> 'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (FF x) (B x)) ==>
       L.Mem (CL_SetModel_lamR L v A FF) (CL_SetModel_piR L v A B))
Proof
  rpt strip_tac >> Cases_on `v = 0` >> gvs [CL_SetModel_lamR_def, CL_SetModel_piR_def]
  >- (irule CL_SetTheory_pt_mem_truthVal >> metis_tac [])
  >> irule CL_SetTheory_graph_mem_piSet >> simp []
QED

(* Lean: ConLeche.SetModel.pt_mem_piR_zero_of  SetModel_Ops.lean:108 *)
Theorem CL_SetModel_pt_mem_piR_zero_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_pt L) (B x)) ==>
       L.Mem (CL_SetTheory_pt L) (CL_SetModel_piR L 0 A B))
Proof
  rpt strip_tac >> irule CL_SetModel_pt_mem_piR_zero >> metis_tac []
QED

(* Lean: ConLeche.SetModel.lamR_eta  SetModel_Ops.lean:155 *)
Theorem CL_SetModel_lamR_eta:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V) (f:'V) (B:'V -> 'V).
       L.Mem f (CL_SetModel_piR L v A B) ==> CL_SetModel_lamR L v A (\(x:'V). CL_SetTheory_app L f x) = f)
Proof
  rpt strip_tac >> Cases_on `v = 0`
  >- (gvs [CL_SetModel_lamR_def] >> metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero])
  >> gvs [CL_SetModel_lamR_def, CL_SetModel_piR_def]
  >> metis_tac [CL_SetTheory_eq_graph_app_of_mem_piSet]
QED

(* Lean: ConLeche.SetModel.appliesTo_lamV  SetModel_Ops.lean:311 *)
Theorem CL_SetModel_appliesTo_lamV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (a:'V) (FF:'V -> 'V).
       CL_SetTheory_IsTy L A ==> L.Mem a A ==> CL_SetModel_AppliesTo L (CL_SetModel_lamV L A FF) a)
Proof
  rpt strip_tac >> Cases_on `CL_SetModel_lamV L A FF = CL_SetTheory_pt L`
  >- simp [CL_SetModel_appliesTo_pt]
  >> fs [CL_SetModel_lamV_eq_graph, CL_SetModel_appliesTo_graph]
QED

(* Lean: ConLeche.SetModel.eq_pt_of_mem_piV  SetModel_Ops.lean:395 *)
Theorem CL_SetModel_eq_pt_of_mem_piV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)) ==>
       L.Mem f (CL_SetModel_piV L A B) ==>
       f = CL_SetTheory_pt L)
Proof
  rpt strip_tac >> fs [CL_SetModel_piV_def, CL_SetModel_propN_def]
  >> metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero]
QED

(* Lean: ConLeche.SetModel.piV_of_empty  SetModel_Ops.lean:402 *)
Theorem CL_SetModel_piV_of_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V). (!(x:'V). ~L.Mem x A) ==> CL_SetModel_piV L A B = CL_SetTheory_unitSet L)
Proof
  rpt strip_tac >> fs [CL_SetModel_piV_def, CL_SetModel_propN_def,
    CL_SetModel_piR_def, CL_SetTheory_truthVal_def]
QED

(* Lean: ConLeche.SetModel.lamV_of_empty  SetModel_Ops.lean:410 *)
Theorem CL_SetModel_lamV_of_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (FF:'V -> 'V). (!(x:'V). ~L.Mem x A) ==> CL_SetModel_lamV L A FF = CL_SetTheory_pt L)
Proof
  rpt strip_tac >> fs [CL_SetModel_lamV_def, CL_SetModel_ptN_def, CL_SetModel_lamR_def]
QED

(* Lean: ConLeche.SetModel.piV_eq_zero  SetModel_Ops.lean:441 *)
Theorem CL_SetModel_piV_eq_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)) ==>
       CL_SetModel_piV L A B = CL_SetModel_piR L 0 A B)
Proof
  rpt strip_tac >> fs [CL_SetModel_piV_def, CL_SetModel_propN_def]
QED

(* Lean: ConLeche.SetModel.piV_eq_pos  SetModel_Ops.lean:447 *)
Theorem CL_SetModel_piV_eq_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num).
       v <> 0 ==>
       (!(A:'V) (B:'V -> 'V) (x:'V).
          L.Mem x A ==>
          ~L.Mem (B x) (CL_SetTheory_univZero L) ==>
          CL_SetModel_piV L A B = CL_SetModel_piR L v A B))
Proof
  rpt strip_tac >> `~(!y. L.Mem y A ==> L.Mem (B y) (CL_SetTheory_univZero L))` by metis_tac []
  >> simp [CL_SetModel_piV_def, CL_SetModel_propN_def, CL_SetModel_piR_def]
QED

(* Lean: ConLeche.SetModel.lamV_eq_pos  SetModel_Ops.lean:455 *)
Theorem CL_SetModel_lamV_eq_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num).
       v <> 0 ==>
       (!(A:'V) (FF:'V -> 'V) (x:'V).
          L.Mem x A ==> FF x <> CL_SetTheory_pt L ==> CL_SetModel_lamV L A FF = CL_SetModel_lamR L v A FF))
Proof
  rpt strip_tac >> `~(!y. L.Mem y A ==> FF y = CL_SetTheory_pt L)` by metis_tac []
  >> simp [CL_SetModel_lamV_def, CL_SetModel_ptN_def, CL_SetModel_lamR_def]
QED

(* Lean: ConLeche.SetModel.mem_piV_of_app  SetModel_Ops.lean:461 *)
Theorem CL_SetModel_mem_piV_of_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V) (B0:'V -> 'V) (B:'V -> 'V).
       L.Mem f (CL_SetModel_piV L A B0) ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B0 x)) ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==>
       (!(x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_app L f x) (B x)) ==>
       L.Mem f (CL_SetModel_piV L A B))
Proof
  rpt strip_tac >>
  `CL_SetModel_lamV L A (\x. CL_SetTheory_app L f x) = f` by
    (qspecl_then [`L`, `A`, `f`, `B0`] mp_tac CL_SetModel_lamV_eta >> simp []) >>
  qspecl_then [`L`, `A`, `\x. CL_SetTheory_app L f x`, `B`] mp_tac CL_SetModel_lamV_mem >> simp []
QED

(* Lean: ConLeche.SetModel.pt_mem_piV_iff  SetModel_Ops.lean:489 *)
Theorem CL_SetModel_pt_mem_piV_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==>
       (L.Mem (CL_SetTheory_pt L) (CL_SetModel_piV L A B) <=>
          (!(x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_pt L) (B x))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> eq_tac
  >- metis_tac [CL_SetModel_app_mem_piV, CL_SetTheory_app_pt]
  >> strip_tac >>
  `!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)` by
    metis_tac [CL_SetTheory_IsTy_def, CL_SetTheory_Strict_def] >>
  simp [CL_SetModel_piV_eq_zero, CL_SetModel_pt_mem_piR_zero_of]
QED

(* Lean: ConLeche.SetModel.piV_subset_mono  SetModel_Ops.lean:499 *)
Theorem CL_SetModel_piV_subset_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V) (B':'V -> 'V).
       (!(x:'V). L.Mem x A ==> CL_SetTheory_Subset L (B x) (B' x)) ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B' x)) ==>
       CL_SetTheory_Subset L (CL_SetModel_piV L A B) (CL_SetModel_piV L A B'))
Proof
  rw [CL_SetTheory_Subset_def] >>
  irule CL_SetModel_mem_piV_of_app >> simp [] >>
  metis_tac [CL_SetModel_app_mem_piV]
QED

(* Lean: ConLeche.SetModel.univ_not_mem_univZero  SetModel_Ops.lean:505 *)
Theorem CL_SetModel_univ_not_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). ~L.Mem (CL_SetTheory_univ L w) (CL_SetTheory_univZero L))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univ L 0)` by
    simp [CL_SetTheory_Derive_Univ_1Theory.CL_SetTheory_univ_zero,
          CL_SetTheory_mem_univZero,
          CL_SetTheory_Derive_Empty_1Theory.CL_SetTheory_empty_subset] >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univ L w)` by
    metis_tac [CL_SetTheory_Derive_Univ_1Theory.CL_SetTheory_univ_mono,
               CL_SetTheory_Subset_def, ZERO_LESS_EQ] >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero, CL_SetTheory_pt_ne_empty]
QED
