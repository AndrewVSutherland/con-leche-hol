Theory CL3_Model_Inductives_BlockRecMem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CL_Semantics_Tower_TowerKit_1 CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetTheory_Derive_Pt
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.hmem_of_pre  Model_Inductives_BlockRecMem.lean:221 *)
Theorem CL_Model_hmem_of_pre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (KK:num) (s:(CL_Name -> num) -> num) (RecTy:(CL_Name -> num) -> num -> CL_Term_Term) (eqs:(CL_Name -> num) -> CL_Term_Term list).
       LENGTH rs = KK ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num). CL_Verify_denote acval envC psi 0 (FST r).type = SOME (RecTy psi i))) ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num).
             acv (FST r).name psi = CL_Semantics_blockRecAV (s psi) KK (RecTy psi) (eqs psi) i)) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_BlockRecPre L (s psi) KK (RecTy psi) (eqs psi) rho) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote acval envC psi 0 (FST r).type = SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta)))))
Proof
  rpt strip_tac >>
  ‘?i. i < KK /\ oEL i rs = SOME r’ by
    (fs [MEM_EL, oEL_EQ_EL] >> metis_tac []) >>
  ‘ta = RecTy psi i’ by metis_tac [SOME_11] >>
  ‘acv (FST r).name psi =
    CL_Semantics_blockRecAV (s psi) KK (RecTy psi) (eqs psi) i’ by
    metis_tac [] >>
  ‘CL_Semantics_BlockRecPre L (s psi) KK (RecTy psi) (eqs psi) rho’ by
    metis_tac [] >>
  drule_then (qspecl_then [‘s psi’, ‘KK’, ‘RecTy psi’, ‘eqs psi’, ‘rho’] mp_tac)
    CL_Semantics_blockRecAV_facts >>
  simp [] >> strip_tac >>
  first_x_assum (qspec_then ‘i’ mp_tac) >> simp []
QED
