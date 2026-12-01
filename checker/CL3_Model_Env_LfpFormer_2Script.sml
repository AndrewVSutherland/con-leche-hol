Theory CL3_Model_Env_LfpFormer_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_LfpTuple CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5
  CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
  CL3_Model_NatEqs_11 CL3_Model_Env_LfpFormer_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.former_app_eq  Model_Env_LfpFormer.lean:78 *)
Theorem CL_Model_former_app_eq:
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
                (!(rho:num -> 'V).
                   FOLDL (CL_SetTheory_app L)
                     (CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi))
                     (CL_Semantics_frameIdx (LENGTH (D.params psi)) rhop) =
                     CL_Model_LfpDatum_holeVal L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) mm)))))
Proof
  rpt strip_tac >>
  ‘CL_Model_LfpClause L (FST mp) D’ by
    metis_tac [CL_Model_EnvModelM_lfpClause_of_mem] >>
  qpat_x_assum ‘CL_Model_LfpClause _ _ _’ (fn h =>
    let val fields = CONJUNCTS (REWRITE_RULE [CL_Model_LfpClause_def] h)
    in MAP_EVERY assume_tac (map (fn i => List.nth (fields,i-1)) [1,6,10,11]) end) >>
  ‘LENGTH (D.pars mm psi) = LENGTH (D.params psi)’ by metis_tac [] >>
  ‘CL_Semantics_Sat L (REVERSE (D.pars mm psi)) rhop’ by metis_tac [] >>
  qabbrev_tac ‘rho0 = CL_Semantics_shiftE (LENGTH (D.params psi)) 0 rhop’ >>
  qabbrev_tac ‘args = CL_Semantics_frameIdx (LENGTH (D.params psi)) rhop’ >>
  qabbrev_tac ‘bt = CL_Semantics_mkPisAV (D.ids mm psi) (CL_Term_Term_sort (D.w psi))’ >>
  ‘CL_Semantics_SpineFit L rho0 (D.pars mm psi) args’ by
    (drule_then (qspecl_then [‘D.pars mm psi’,‘rhop’] mp_tac)
       CL_Model_spineFit_frameIdx_of_sat >>
     simp [Abbr ‘rho0’, Abbr ‘args’]) >>
  ‘CL_Semantics_SpineFit L rho0 (D.params psi) args’ by
    (drule_then (qspecl_then [‘D.params psi’,‘rhop’] mp_tac)
       CL_Model_spineFit_frameIdx_of_sat >>
     simp [Abbr ‘rho0’, Abbr ‘args’]) >>
  ‘CL_Semantics_consList args rho0 = rhop’ by
    simp [Abbr ‘rho0’, Abbr ‘args’, CL_Semantics_consList_frameIdx] >>
  ‘L.Mem (CL_Semantics_interp L rho0 (FST mp (CL_Model_LfpDatum_member D mm) psi))
     (CL_Semantics_interp L rho0 (CL_Semantics_mkPisAV (D.pars mm psi) bt))’ by
    (simp [Abbr ‘bt’] >>
     metis_tac [REWRITE_RULE [CL_Model_mkPisAV_append'] CL_Model_EnvModelM_member_mem_tower]) >>
  ‘L.Mem (FOLDL (CL_SetTheory_app L)
        (CL_Semantics_interp L rho0 (FST mp (CL_Model_LfpDatum_member D mm) psi)) args)
     (CL_Semantics_interp L rhop bt)’ by
    (drule_then (qspecl_then [‘bt’,‘D.pars mm psi’,‘rho0’,‘args’,
       ‘CL_Semantics_interp L rho0 (FST mp (CL_Model_LfpDatum_member D mm) psi)’] mp_tac)
       CL_Model_foldl_app_mem_mkPisAV_pos >> simp []) >>
  ‘CL_SetTheory_InTupleSpaceU L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop)
      (CL_Model_LfpDatum_carrier L D psi rhop)’ by
    (simp [CL_Model_LfpDatum_carrier_def] >>
     metis_tac [CL_SetTheory_InTupleSpace_toU, CL_SetTheory_lfpTuple_mem]) >>
  ‘L.Mem (CL_Model_LfpDatum_holeVal L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) mm)
     (CL_Semantics_interp L rhop bt)’ by
    (simp [Abbr ‘bt’] >> metis_tac [CL_Model_LfpDatum_holeVal_mem]) >>
  ‘CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi) =
   CL_Semantics_interp L rho0 (FST mp (CL_Model_LfpDatum_member D mm) psi)’ by
    metis_tac [CL_Model_acval_interp_closed] >>
  asm_simp_tac bool_ss [] >>
  drule_then irule CL_Model_eq_of_mem_mkPisAV_pos >>
  qexistsl_tac [‘CL_Term_Term_sort (D.w psi)’, ‘D.ids mm psi’, ‘rhop’] >>
  fs [Abbr ‘bt’] >>
  rpt strip_tac >>
  ‘FOLDL (CL_SetTheory_app L)
       (CL_Semantics_interp L rho0 (FST mp (CL_Model_LfpDatum_member D mm) psi)) (args ++ bs) =
     CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi rhop mm)
       (CL_Semantics_tupW L (D.u mm psi) bs)’ by
    (qpat_x_assum ‘!m. m < D.k ==> !p r a i. _’
       (qspec_then ‘mm’ mp_tac) >> simp [] >>
     disch_then (qspecl_then [‘psi’, ‘rho0’, ‘args’, ‘bs’] mp_tac) >> simp []) >>
  fs [rich_listTheory.FOLDL_APPEND] >>
  metis_tac [CL_Model_LfpDatum_holeVal_app]
QED
