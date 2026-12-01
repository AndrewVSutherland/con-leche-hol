Theory CL3_SetModel_Access_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Tg_1 CL3_SetModel_Iter_1
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_SetModel_Access_1 CL3_SetModel_Access_2
  CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.AccIter.stage_mem  SetModel_Access.lean:198 *)
Theorem CL_SetTheory_AccIter_stage_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V).
       w <> 0 ==>
       L.Mem A (CL_SetTheory_tg L w) ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(T:'V CL_SetTheory_BT). CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_AccIter_stage L Is Phi A T)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  disch_tac >> disch_tac >> disch_tac >>
  ho_match_mp_tac inftreeTheory.inftree_ind >>
  simp [oneTheory.one, CL_SetTheory_AccIter_stage_leaf,
        CL_SetTheory_AccIter_stage_node, CL_SetTheory_AccIter_emptyTup_mem] >>
  rpt strip_tac >>
  qpat_x_assum ‘CL_SetTheory_MapsTuple _ _ _ _ _’
    (irule o REWRITE_RULE [CL_SetTheory_MapsTuple_def]) >>
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_AccIter_unionTup_def] >>
  irule CL_SetTheory_famOf_mem_famSpace >> simp [] >>
  rw [] >>
  irule CL_SetTheory_strictU_famUnion_mem >> simp [] >>
  rw [] >>
  irule CL_SetTheory_famSpace_app >> simp [] >>
  qexists_tac ‘Is m’ >> fs [CL_SetTheory_InTupleSpace_def]
QED

(* Lean: ConLeche.SetTheory.AccIter.mem_limTup  SetModel_Access.lean:207 *)
Theorem CL_SetTheory_AccIter_mem_limTup:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V) (m:num) (i:'V) (y:'V).
       L.Mem i (Is m) ==>
       (L.Mem y (CL_SetTheory_app L (CL_SetTheory_AccIter_limTup L Is Phi A m) i) <=>
        (?(T:'V CL_SetTheory_BT). L.Mem y (CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A T m) i))))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_AccIter_limTup_def, CL_SetTheory_app_famOf] >>
  ‘!z x. L.Mem z (L.sUnion x) <=> ?s. L.Mem s x /\ L.Mem z s’
    by fs [CL_SetTheory_def] >>
  ‘!f x z. L.Mem z (L.image f x) <=> ?c. L.Mem c x /\ z = f c’
    by fs [CL_SetTheory_def] >>
  asm_simp_tac (srw_ss()) [] >>
  eq_tac >> rpt strip_tac
  >- (qexists_tac ‘CL_SetTheory_AccIter_pick L A c’ >> gvs []) >>
  rename1 ‘L.Mem y (CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A TT m) i)’ >>
  Q.SUBGOAL_THEN ‘?U. CL_SetTheory_AccIter_code L A U = CL_SetTheory_AccIter_code L A TT’
    ASSUME_TAC >- (qexists_tac ‘TT’ >> simp []) >>
  ‘CL_SetTheory_AccIter_code L A (CL_SetTheory_AccIter_pick L A (CL_SetTheory_AccIter_code L A TT)) =
   CL_SetTheory_AccIter_code L A TT’
    by (simp [CL_SetTheory_AccIter_pick_def] >>
        qpat_x_assum ‘?U. CL_SetTheory_AccIter_code L A U = _’
          (ACCEPT_TAC o SELECT_RULE)) >>
  ‘CL_SetTheory_AccIter_stage L Is Phi A (CL_SetTheory_AccIter_pick L A (CL_SetTheory_AccIter_code L A TT)) =
   CL_SetTheory_AccIter_stage L Is Phi A TT’
    by (irule CL_SetTheory_AccIter_stage_eq_of_code >> simp []) >>
  qexists_tac ‘CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A TT m) i’ >>
  simp [] >> qexists_tac ‘CL_SetTheory_AccIter_code L A TT’ >>
  ‘!z x. L.Mem z (L.power x) <=> CL_SetTheory_Subset L z x’
    by fs [CL_SetTheory_def, CL_SetTheory_Subset_def] >>
  simp [CL_SetTheory_AccIter_code_sub]
QED

(* Lean: ConLeche.SetTheory.AccIter.limTup_mem  SetModel_Access.lean:222 *)
Theorem CL_SetTheory_AccIter_limTup_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V).
       w <> 0 ==>
       L.Mem A (CL_SetTheory_tg L w) ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_AccIter_limTup L Is Phi A))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_AccIter_limTup_def] >>
  irule CL_SetTheory_famOf_mem_famSpace >> simp [] >>
  rw [] >>
  ‘L.Mem (L.power (CL_SetTheory_accPaths L A)) (CL_SetTheory_tg L w)’
    by (irule CL_IsTGUniverse_power_mem >>
        simp [CL_SetTheory_tg_isTGUniverse, CL_SetTheory_accPaths_mem]) >>
  irule CL_SetTheory_strictU_famUnion_mem >> simp [] >>
  rw [] >>
  irule CL_SetTheory_famSpace_app >> simp [] >>
  qexists_tac ‘Is m’ >> simp [] >>
  metis_tac [CL_SetTheory_AccIter_stage_mem, CL_SetTheory_InTupleSpace_def]
QED
