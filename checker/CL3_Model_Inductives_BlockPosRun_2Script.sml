Theory CL3_Model_Inductives_BlockPosRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Env CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Kernel_Expr CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_LfpFormer_1
  CL3_Model_Env_LfpFormer_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_Inductives_BlockPosRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.formerApp_mem  Model_Inductives_BlockPosRun.lean:208 *)
Theorem CL_Model_formerApp_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvTb:CL_ConstantVal) (caps:CL_IndCaps) (nP:num) (nI:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerInEnv L env (FST mp) cvTb caps ==>
          CL_Model_FormerData L env (FST mp) cvTb (nP + nI) resSort pps ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP (pps psi))) rho ==>
             L.Mem
               (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (FST mp cvTb.name psi))
                  (CL_Semantics_frameIdx nP rho))
               (CL_Semantics_interp L rho
                  (CL_Semantics_mkPisAV (DROP nP (pps psi)) (CL_Term_Term_sort (CL_Level_eval psi resSort)))))))
Proof
  rpt strip_tac >>
  `LENGTH (pps psi) = nP + nI` by fs [CL_Model_FormerData_def] >>
  `LENGTH (TAKE nP (pps psi)) = nP` by
    simp [LENGTH_TAKE] >>
  `CL_Semantics_SpineFit L (CL_Semantics_shiftE nP 0 rho)
     (TAKE nP (pps psi)) (CL_Semantics_frameIdx nP rho)` by
    (mp_tac (Q.SPEC `L` CL_Model_spineFit_frameIdx_of_sat) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`TAKE nP (pps psi)`, `rho`] mp_tac) >>
     simp []) >>
  `CL_Verify_denote (FST mp) env psi 0 cvTb.type =
     SOME (CL_Semantics_mkPisAV (TAKE nP (pps psi))
       (CL_Semantics_mkPisAV (DROP nP (pps psi))
         (CL_Term_Term_sort (CL_Level_eval psi resSort))))` by
    (once_rewrite_tac [GSYM CL_Model_mkPisAV_append'] >>
     fs [CL_Model_FormerData_def]) >>
  `L.Mem (CL_Semantics_interp L (CL_Semantics_shiftE nP 0 rho)
           (FST mp cvTb.name psi))
         (CL_Semantics_interp L (CL_Semantics_shiftE nP 0 rho)
           (CL_Semantics_mkPisAV (TAKE nP (pps psi))
             (CL_Semantics_mkPisAV (DROP nP (pps psi))
               (CL_Term_Term_sort (CL_Level_eval psi resSort)))))` by
    (mp_tac (Q.SPEC `L` CL_Model_FormerInEnv_mem) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`cvTb`, `caps`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`psi`,
       `CL_Semantics_mkPisAV (TAKE nP (pps psi))
          (CL_Semantics_mkPisAV (DROP nP (pps psi))
            (CL_Term_Term_sort (CL_Level_eval psi resSort)))`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `CL_Semantics_shiftE nP 0 rho` ACCEPT_TAC)) >>
  `CL_Semantics_interp L rho (FST mp cvTb.name psi) =
   CL_Semantics_interp L (CL_Semantics_shiftE nP 0 rho) (FST mp cvTb.name psi)` by
    (mp_tac (Q.SPEC `L` CL_Model_acval_interp_closed) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`cvTb.name`, `psi`, `rho`,
       `CL_Semantics_shiftE nP 0 rho`] ACCEPT_TAC)) >>
  mp_tac (Q.SPEC `L` CL_Model_foldl_app_mem_mkPisAV_pos) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [
    `CL_Semantics_mkPisAV (DROP nP (pps psi))
       (CL_Term_Term_sort (CL_Level_eval psi resSort))`,
    `TAKE nP (pps psi)`, `CL_Semantics_shiftE nP 0 rho`,
    `CL_Semantics_frameIdx nP rho`,
    `CL_Semantics_interp L (CL_Semantics_shiftE nP 0 rho) (FST mp cvTb.name psi)`]
    mp_tac) >>
  simp [CL_Semantics_consList_frameIdx]
QED
