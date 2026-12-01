Theory CL3_Model_Env_BlockLfpTup_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_Semantics_Interp_1 CLT_Semantics_Tower_TowerKit CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Env_BlockLfpTup_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.holeVal_mem  Model_Env_BlockLfpTup.lean:79 *)
Theorem CL_Model_LfpDatum_holeVal_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum).
       D.k <= D.N ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V).
          CL_SetTheory_InTupleSpaceU L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          (!(t:num).
             t < D.k ==>
             (!(ab:CL_Term_Term list).
                ab = D.ids t psi ==>
                L.Mem (CL_Model_LfpDatum_holeVal L D psi rhop X t)
                  (CL_Semantics_interp L rhop (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (D.w psi))))))))
Proof
  rw [CL_Model_LfpDatum_holeVal_def, CL_SetTheory_InTupleSpaceU_def,
      CL_Model_LfpDatum_idx_def] >>
  `t < D.N` by decide_tac >>
  irule CL_Model_holeFam_mem_mkPisAV >>
  simp [CL_Semantics_interp_sort, CL_SetTheory_IsTy_univ] >>
  rpt strip_tac >>
  metis_tac [CL_SetTheory_famSpaceIn_app, CL_Semantics_tupW_mem]
QED
