Theory CL3_Model_Inductives_TargetCallLand_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_TypeU_1 CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_LfpTuple CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_Model_Env_LfpFormer_1 CL3_Model_Env_LfpFormer_2
  CL3_Model_Inductives_TargetCallLand_1 CL3_Model_Inductives_TargetCallLand_2
  CL3_Model_Inductives_TargetCallLand_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.former_foldl_mem  Model_Inductives_TargetCallLand.lean:123 *)
Theorem CL_Model_former_foldl_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(psi:CL_Name -> num) (rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
                (!(rho:num -> 'V) (is:'V list).
                   LENGTH is = LENGTH (D.ids mm psi) ==>
                   L.Mem (CL_Semantics_tupW L (D.u mm psi) is) (CL_Model_LfpDatum_idx L D psi rhop mm) ==>
                   (!(y:'V).
                      L.Mem y
                        (FOLDL (CL_SetTheory_app L)
                           (CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi))
                           (CL_Semantics_frameIdx (LENGTH (D.params psi)) rhop ++ is)) ==>
                      CL_Semantics_SpineFit L rhop (D.ids mm psi) is /\
                      L.Mem y
                        (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi rhop mm)
                           (CL_Semantics_tupW L (D.u mm psi) is))))))))
Proof
  rpt strip_tac >>
  `FOLDL (CL_SetTheory_app L)
      (CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi))
      (CL_Semantics_frameIdx (LENGTH (D.params psi)) rhop) =
    CL_Model_LfpDatum_holeVal L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) mm`
    by metis_tac [CL_Model_former_app_eq] >>
  `CL_Model_LfpClause L (FST mp) D`
    by metis_tac [CL_Model_EnvModelM_lfpClause_of_mem] >>
  `mm < D.N` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     decide_tac) >>
  `CL_Semantics_IdxOk L (D.u mm psi) rhop (D.ids mm psi)` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _`
       (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     metis_tac []) >>
  `L.Mem (CL_Model_LfpDatum_carrier L D psi rhop mm)
     (CL_SetTheory_famSpace L (D.w psi) (CL_Model_LfpDatum_idx L D psi rhop mm))` by
    (drule CL_SetTheory_lfpTuple_mem >>
     disch_then (qspecl_then [`D.w psi`, `D.N`, `CL_Model_LfpDatum_idx L D psi rhop`, `D.Phi psi rhop`] mp_tac) >>
     simp [CL_SetTheory_InTupleSpace_def, CL_Model_LfpDatum_carrier_def] >>
     disch_then (qspec_then `mm` mp_tac) >> simp []) >>
  `!ws. CL_Semantics_SpineFit L rhop (D.ids mm psi) ws ==>
    CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi rhop mm)
      (CL_Semantics_tupW L (D.u mm psi) ws) <> CL_SetTheory_pt L` by
    (gen_tac >> disch_tac >>
     `L.Mem (CL_Semantics_tupW L (D.u mm psi) ws)
       (CL_Model_LfpDatum_idx L D psi rhop mm)` by
       (simp [CL_Model_LfpDatum_idx_def] >> metis_tac [CL_Semantics_tupW_mem]) >>
     `L.Mem (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi rhop mm)
       (CL_Semantics_tupW L (D.u mm psi) ws)) (CL_SetTheory_strictU L (D.w psi))` by
       metis_tac [CL_SetTheory_famSpace_app] >>
     metis_tac [CL_SetTheory_IsTy_of_mem_strictU, CL_SetTheory_IsTy_ne_pt]) >>
  `!k. CL_Semantics_SpineFit L rhop (TAKE k (D.ids mm psi)) (TAKE k is) ==>
     ?ws. CL_Semantics_SpineFit L rhop (D.ids mm psi) ws /\ TAKE k ws = TAKE k is` by
    (fs [CL_Model_LfpDatum_idx_def] >> metis_tac [CL_Model_idx_ext_of_tupW_mem]) >>
  `FOLDL (CL_SetTheory_app L)
     (CL_Model_LfpDatum_holeVal L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) mm) is <>
   CL_SetTheory_pt L` by
    (simp [CL_Model_LfpDatum_holeVal_def] >>
     irule CL_Model_holeFam_foldl_ne_pt >> simp []) >>
  qpat_x_assum `L.Mem y (FOLDL _ _ _)` mp_tac >> simp [FOLDL_APPEND] >>
  metis_tac [CL_Model_holeVal_foldl_mem]
QED
