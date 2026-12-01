Theory CL3_Model_Inductives_TargetGraph_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_4
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHoleFitRel_iff  Model_Inductives_TargetGraph.lean:35 *)
Theorem CL_Model_blockHoleFitRel_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L env mo names d ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (mem:num -> num) (xs:'V list) (c:num) (i:'V) (j:num) (fs:'V list).
             CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) ==>
             mem c < CL_Model_BlockData_N d ==>
             L.Mem i (CL_Model_BlockData_idx L d psi (CL_Semantics_consList (TAKE d.nP xs) rho) (mem c)) ==>
             (CL_Model_blockHoleFitRel L d psi rho mem xs c i j fs <=>
                CL_Model_blockDeclaredFitRel L d psi rho mem xs c i j fs))))
Proof
  rpt strip_tac
  >> ‘CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
        (CL_Semantics_consList (TAKE d.nP xs) rho)’ by
       metis_tac [CL_Model_BlockData_satOfSpine]
  >> ‘!rhop. CL_Model_LfpDatum_carrier L (CL_Model_BlockData_toLfp d) psi rhop =
             CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
               (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop)’ by
       (gen_tac
        >> ‘CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop =
            CL_Model_BlockData_idx L d psi rhop’ by
             simp [FUN_EQ_THM, CL_Model_LfpDatum_idx_def,
                   CL_Model_BlockData_toLfp_def, CL_Model_BlockData_idx_def]
        >> simp [CL_Model_LfpDatum_carrier_def]
        >> simp [CL_Model_BlockData_toLfp_def])
  >> simp [CL_Model_blockHoleFitRel_def, CL_Model_blockDeclaredFitRel_def]
  >> qpat_x_assum ‘CL_Model_BlockModelAt _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_BlockModelAt_def])
  >> qpat_x_assum
       ‘!p r. _ ==> !k. _ ==> !t. _ ==> !n f.
          _ <=> CL_Model_BlockData_DeclaredFit _ _ p r t k n f’
       (qspecl_then [‘psi’, ‘CL_Semantics_consList (TAKE d.nP xs) rho’] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then ‘mem c’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then ‘i’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [‘j’, ‘fs’] ACCEPT_TAC)
QED
