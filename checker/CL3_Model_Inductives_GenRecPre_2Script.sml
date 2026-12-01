Theory CL3_Model_Inductives_GenRecPre_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck CLT_Term_Subst CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_BlockRecPreHpre_1 CL3_Model_Inductives_BlockRecPreHpre_2
  CL3_Model_Inductives_BlockRecPreHpre_3 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_TargetOutChain_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRecPre_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genClsEqs_eq  Model_Inductives_GenRecPre.lean:77 *)
Theorem CL_Model_genClsEqs_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Semantics_iotaEqsAV (LENGTH (CL_tgtRs out)) (CL_Model_blockRecNCt (CL_tgtRs out))
            (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi)
            (CL_Model_tgtFdomsK (LENGTH (CL_tgtRs out)) (FST mpC) envC pp out psi)
            (\(c:num) (j:num).
               CL_Model_liftEsK (LENGTH (CL_tgtRs out))
                 (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) +
                    LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j))
                 (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j))
            (CL_Model_tgtMkK (LENGTH (CL_tgtRs out)) (FST mpC) envC pp out psi)
            (ihs psi)
            (\(c:num) (j:num).
               CL_Term_Term_liftN (LENGTH (CL_tgtRs out)) (Rb0 psi c j)
                 (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) +
                    LENGTH (CL_Model_tgtFdomsK (LENGTH (CL_tgtRs out)) (FST mpC) envC pp out psi c j) +
                    LENGTH (ihs psi c j))) =
            CL_Model_blockRecEqs (CL_Model_blockRecNCt (CL_tgtRs out)) (CL_tgtRs out)
              (\(psi':CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi')
              (\(psi':CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi')
              (\(psi':CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi')
              ihs
              (\(psi':CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi')
              Rb0
              psi))
Proof
  rpt strip_tac >>
  let
    fun abstractLastTwo def =
      let
        val th = SPEC_ALL def
        val j :: c :: _ = rev (snd (strip_comb (lhs (concl th))))
      in
        GEN_ALL (CONV_RULE (LAND_CONV (DEPTH_CONV ETA_CONV)) (ABS c (ABS j th)))
      end
  in
    simp [CL_Model_blockRecEqs_def, CL_Model_blockIotaEqsAV_def,
          abstractLastTwo CL_Model_tgtFdomsK_def,
          abstractLastTwo CL_Model_tgtMkK_def, CL_Model_tgtFdomsK_def,
          CL_Model_liftEsK_def, CL_Model_liftDomsK_length]
  end >>
  irule CL_Model_iotaEqsAV_congr >> simp [] >> rpt strip_tac >>
  qspec_then `L` mp_tac CL_Model_blockRecPdomsK_run >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`, `pp`, `CL_tgtRs out`, `FF`, `mpC`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`, `EL c (CL_tgtRs out)`] mp_tac) >>
  impl_tac >- simp [oEL_EQ_EL] >>
  disch_then (qspecl_then [`psi`, `LENGTH (CL_tgtRs out)`] mp_tac) >>
  simp [CL_Model_blockRecPdomsK_def]
QED
