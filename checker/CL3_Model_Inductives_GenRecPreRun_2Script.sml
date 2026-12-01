Theory CL3_Model_Inductives_GenRecPreRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_ClassRead CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_BlockDatum_1
  CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4
  CL3_Model_Inductives_BlockDatum_5 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Kernel_Inductives_BlockShape_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRecPreRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRun_mN  Model_Inductives_GenRecPreRun.lean:277 *)
Theorem CL_Model_genRun_mN:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          (!(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
             d = (CL_Model_blockDataOf L p pk uOfD ppsOf) ==>
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==>
                (CL_Model_tgtMajor out c).member = NONE ==>
                CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c)) ==>
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==>
                CL_Model_tgtClsM mc p out c < (CL_Model_tgtClsD d Dc out c).N))))
Proof
  rpt strip_tac >>
  Cases_on `(CL_Model_tgtMajor out c).member` >>
  simp [CL_Model_tgtClsM_def, CL_Model_tgtClsD_def]
  >- (
    `CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c)
       (Dc c) (mc c) (cvc c)` by metis_tac [] >>
    pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_TgtOutCls_def]) >>
    `CL_Model_LfpClause L (FST mpC) (Dc c)` by
      (qpat_x_assum `CL_SetTheory L` (fn h =>
        mp_tac (Q.SPECL [`envC`, `mpC`]
          (MATCH_MP CL_Model_EnvModelM_lfpClause_of_mem h))) >>
       metis_tac []) >>
    pop_assum (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_Model_LfpClause_def]) >>
    metis_tac [LESS_LESS_EQ_TRANS]) >>
  `CL_BlockShape_recTgtAt p c = x` by
    metis_tac [Q.SPECL [`FF`, `env1`, `envC`, `p`, `nb`, `pos`, `block`, `out`, `R`]
      CL_Model_genRun_recTgt] >>
  `x < CL_BlockShape_k p` by (
    mp_tac (Q.SPECL [`FF`, `env1`, `envC`, `p`, `nb`, `pos`, `block`, `out`, `R`]
      CL_Model_genRun_at) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `c` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    strip_tac >>
    metis_tac [Q.SPECL [`FF`, `env1`, `envC`, `p`, `nb`, `pos`, `block`, `out`, `R`]
      CL_Model_genRun_member]) >>
  simp [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def,
    CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def]
QED

(* Lean: ConLeche.Model.genRun_din  Model_Inductives_GenRecPreRun.lean:306 *)
Theorem CL_Model_genRun_din:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       MEM (CL_Model_BlockData_toLfp d) (SND mpC) ==>
       (!(c:num).
          c < LENGTH (CL_tgtRs out) ==>
          (CL_Model_tgtMajor out c).member = NONE ==>
          CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c)) ==>
       (!(c:num). c < LENGTH (CL_tgtRs out) ==> MEM (CL_Model_tgtClsD d Dc out c) (SND mpC)))
Proof
  rpt strip_tac >>
  Cases_on `(CL_Model_tgtMajor out c).member` >>
  simp [CL_Model_tgtClsD_def] >>
  metis_tac [CL_Model_TgtOutCls_def]
QED
