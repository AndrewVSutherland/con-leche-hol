Theory CL3_Model_Inductives_BlockRecPreRun_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Verify_Denote CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecRead_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecTy_univ_run  Model_Inductives_BlockRecPreRun.lean:347 *)
Theorem CL_Model_blockRecTy_univ_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (?(us:CL_Level list).
             !(psi:CL_Name -> num) (c:num).
               c < LENGTH rs ==>
               (!(rho:num -> 'V).
                  L.Mem (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi c))
                    (CL_SetTheory_univ L (CL_Model_maxLevelEval us psi)) /\
                  CL_Semantics_WellDenoted L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi c)))))
Proof
  rpt strip_tac >>
  `!c. c < LENGTH rs ==>
     ?u. !psi rho.
       L.Mem (CL_Semantics_interp L rho
         (CL_Model_blockRecTyAV (FST mpC) envC rs psi c))
         (CL_SetTheory_univ L (CL_Level_eval psi u)) /\
       CL_Semantics_WellDenoted L rho
         (CL_Model_blockRecTyAV (FST mpC) envC rs psi c)` by
    (gen_tac >> disch_tac >>
     `MEM (EL c rs) rs` by simp [EL_MEM] >>
     `oEL c rs = SOME (EL c rs)` by simp [oEL_THM] >>
     qspec_then `L` mp_tac CL_Model_recStage_tyReads >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`p`, `rs`, `FF`] mp_tac) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspec_then `EL c rs` mp_tac) >>
     asm_simp_tac bool_ss [] >>
     strip_tac >> qexists_tac `u` >> rpt gen_tac >>
     first_x_assum (qspec_then `psi` strip_assume_tac) >>
     `CL_Model_blockRecTyAV (FST mpC) envC rs psi c = ta` by
       metis_tac [CL_Model_blockRecTyAV_eq] >>
     simp []) >>
  qspec_then `L` mp_tac CL_Model_exists_uniform_univ >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then
    [`LENGTH rs`, `\psi c rho. CL_Semantics_interp L rho
        (CL_Model_blockRecTyAV (FST mpC) envC rs psi c)`]
    (mp_tac o BETA_RULE)) >>
  impl_tac >- metis_tac [] >>
  strip_tac >> qexists_tac `us` >> metis_tac []
QED
