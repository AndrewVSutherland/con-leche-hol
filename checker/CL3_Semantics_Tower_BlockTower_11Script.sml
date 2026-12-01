Theory CL3_Semantics_Tower_BlockTower_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_LfpFam
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.app_blockPhi  Semantics_Tower_BlockTower.lean:890 *)
Theorem CL_Semantics_app_blockPhi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (Xs:num -> 'V) (m:num) (t:'V).
       L.Mem t (CL_Semantics_idxSet L (uf m) rhop (Idss m)) ==>
       CL_SetTheory_app L (CL_Semantics_blockPhiG L k w rhop uf Idss Chs Xs m) t =
         CL_Semantics_blockStepG L w rhop Chs m (CL_Semantics_ndMkTowerSet L Xs 0 k) t)
Proof
  rw [CL_Semantics_blockPhiG_def] >>
  irule CL_SetTheory_app_famOf >> simp []
QED

(* Lean: ConLeche.Semantics.blockPhi_maps_of  Semantics_Tower_BlockTower.lean:896 *)
Theorem CL_Semantics_blockPhi_maps_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       CL_SetTheory_MapsTuple L w k (CL_Semantics_blockIdx L uf rhop Idss)
         (CL_Semantics_blockPhiG L k w rhop uf Idss Chs))
Proof
  rw [CL_SetTheory_MapsTuple_def] >>
  `L.Mem (CL_Semantics_ndMkTowerSet L X 0 k)
     (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by
    (irule CL_Semantics_ndMkTowerSet_mem_famsSpaceB >> simp []) >>
  rw [CL_SetTheory_InTupleSpace_def, CL_Semantics_blockPhiG_def,
      CL_Semantics_blockIdx_def] >>
  irule CL_SetTheory_famOf_mem_famSpace >> simp [] >>
  metis_tac [CL_Semantics_blockStepG_strictU]
QED
