Theory CL3_Model_Inductives_BlockRecPreHpre_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Kernel_Name_1
  CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecPreHpre_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecLevel_run  Model_Inductives_BlockRecPreHpre.lean:131 *)
Theorem CL_Model_blockRecLevel_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (?(s:(CL_Name -> num) -> num).
             (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL i rs = SOME r ==>
                (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                   (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==> s psi1 = s psi2)) /\
             (!(psi:CL_Name -> num) (rho:num -> 'V) (c:num).
                c < LENGTH rs ==>
                L.Mem (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi c))
                  (CL_SetTheory_univ L (s psi)) /\
                CL_Semantics_WellDenoted L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi c)))))
Proof
  rpt strip_tac >>
  drule CL_Model_blockRecTy_univ_run >>
  disch_then (qspecl_then [`envC`, `mpC`, `p`, `rs`, `FF`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  qabbrev_tac `lps = (FST (EL 0 rs)).levelParams` >>
  qabbrev_tac `restrict = \psi q. if MEM q lps then psi q else (0:num)` >>
  qexists_tac `\psi. CL_Model_maxLevelEval us (restrict psi)` >>
  conj_tac
  >- (rpt strip_tac >>
      `0 < LENGTH rs` by (fs [oEL_EQ_EL] >> decide_tac) >>
      `oEL 0 rs = SOME (EL 0 rs)` by simp [oEL_THM] >>
      `lps = (FST r).levelParams` by
        (unabbrev_all_tac >> metis_tac [CL_Model_recStage_lps]) >>
      `restrict psi1 = restrict psi2` by
        (simp [Abbr `restrict`, FUN_EQ_THM] >> rw [] >> simp []) >>
      simp []) >>
  rpt gen_tac >> disch_tac >>
  `0 < LENGTH rs` by decide_tac >>
  `oEL 0 rs = SOME (EL 0 rs)` by simp [oEL_THM] >>
  `CL_Model_blockRecTyAV (FST mpC) envC rs psi c =
   CL_Model_blockRecTyAV (FST mpC) envC rs (restrict psi) c` by
    (drule CL_Model_blockRecTyAV_params_ext >>
     disch_then (qspecl_then
       [`envC`, `mpC`, `p`, `rs`, `FF`, `0`, `EL 0 rs`,
        `psi`, `restrict psi`, `c`] mp_tac) >>
     simp [Abbr `restrict`, Abbr `lps`]) >>
  first_x_assum (qspecl_then [`restrict psi`, `c`] mp_tac) >>
  simp [] >> disch_then (qspec_then `rho` mp_tac) >> simp []
QED
