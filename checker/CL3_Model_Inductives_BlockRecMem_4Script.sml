Theory CL3_Model_Inductives_BlockRecMem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape CLT_Model_Currency CLT_Verify_Denote
  CL3_Model_Inductives_BlockRecRead_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.hrd_of_pre  Model_Inductives_BlockRecMem.lean:261 *)
Theorem CL_Model_hrd_of_pre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (KK:num) (s:(CL_Name -> num) -> num) (RecTy:(CL_Name -> num) -> num -> CL_Term_Term) (eqs:(CL_Name -> num) -> CL_Term_Term list).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          LENGTH rs = KK ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num).
                CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME (RecTy psi i))) ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num).
                acv (FST r).name psi = CL_Semantics_blockRecAV (s psi) KK (RecTy psi) (eqs psi) i)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_BlockRecPre L (s psi) KK (RecTy psi) (eqs psi) rho) ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (!(psi:CL_Name -> num).
                ?(ta:CL_Term_Term).
                  CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
                  (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta) /\
                  (!(rho:num -> 'V).
                     L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta))))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> ntac 5 disch_tac >>
  qspec_then `L` mp_tac CL_Model_hrd_of_mem >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`p`, `rs`, `FF`, `acv`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then match_mp_tac >>
  qspec_then `L` mp_tac CL_Model_hmem_of_pre >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then
    [`FST mpC`, `envC`, `rs`, `acv`, `KK`, `s`, `RecTy`, `eqs`] mp_tac) >>
  simp []
QED
