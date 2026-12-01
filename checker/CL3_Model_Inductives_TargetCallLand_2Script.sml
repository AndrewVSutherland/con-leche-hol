Theory CL3_Model_Inductives_TargetCallLand_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetModel_TupleTower CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Model_Inductives_TargetCallLand_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem take_replicate_length[local]:
  !k n x. TAKE k (REPLICATE n x) = REPLICATE (LENGTH (TAKE k (REPLICATE n x))) x
Proof
  rpt gen_tac >> simp [LIST_EQ_REWRITE, LENGTH_REPLICATE] >>
  rw [LENGTH_TAKE_EQ, LENGTH_REPLICATE] >>
  `x' < k /\ x' < n` by decide_tac >>
  simp [EL_TAKE, EL_REPLICATE]
QED

(* Lean: ConLeche.Model.idx_ext_of_tupW_mem  Model_Inductives_TargetCallLand.lean:85 *)
Theorem CL_Model_idx_ext_of_tupW_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list) (is:'V list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       LENGTH is = LENGTH Ids ==>
       L.Mem (CL_Semantics_tupW L u is) (CL_Semantics_idxSet L u rhop Ids) ==>
       (!(k:num).
          CL_Semantics_SpineFit L rhop (TAKE k Ids) (TAKE k is) ==>
          (?(ws:'V list). CL_Semantics_SpineFit L rhop Ids ws /\ TAKE k ws = TAKE k is)))
Proof
  rw [CL_Semantics_IdxOk_def] >>
  `?ws. CL_Semantics_SpineFit L rhop Ids ws /\
        CL_Semantics_tupW L u is = CL_Semantics_tupW L u ws`
    by metis_tac [CL_Semantics_mem_idxSet_elim] >>
  `LENGTH ws = LENGTH Ids` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  qexists_tac `ws` >> simp [] >>
  Cases_on `u = 0` >-
    (`CL_Semantics_FieldsBound L 0 rhop (TAKE k Ids)` by
       metis_tac [CL_Model_fieldsBound_take] >>
     `ws = REPLICATE (LENGTH Ids) (CL_SetTheory_pt L)` by
       metis_tac [CL_Semantics_spineFit_zero_replicate] >>
     `TAKE k is = REPLICATE (LENGTH (TAKE k Ids)) (CL_SetTheory_pt L)` by
       metis_tac [CL_Semantics_spineFit_zero_replicate] >>
     PURE_ASM_REWRITE_TAC [] >>
     PURE_ONCE_REWRITE_TAC [take_replicate_length] >>
     simp [LENGTH_TAKE_EQ, LENGTH_REPLICATE]) >>
  `is = ws` by metis_tac [CL_Semantics_tupW_pos, CL_SetTheory_Tower_mkTower_inj] >>
  simp []
QED
