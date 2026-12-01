Theory CL3_Model_Inductives_GenClassNodes_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetNodePres_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenClassNodes_1 CL3_Model_Inductives_GenClassNodes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genClassInd  Model_Inductives_GenClassNodes.lean:240 *)
Theorem CL_Model_genClassInd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env) (pp:CL_BlockShape)
      (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
      (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
      (dR:'V CL_Model_BlockData) (isRecR:bool)
      (A:num -> (CL_Name -> num) -> CL_Term_Term)
      (kindsR:CL_NestFieldKind list list list) (nfsR:CL_Expr list list) (posR:CL_NestState).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_Model_GenRecCtx L FF block envC envI pp out mpC dR isRecR A kindsR nfsR posR ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp (CL_blockNestedBit pp kindsR) posR block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp (CL_blockNestedBit pp kindsR) posR block out R) ==>
          (!(e:CL_NestCtorNf). MEM e (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs ==> CL_ScB pp.nP e.ty) ==>
          (!(Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==>
                (CL_Model_tgtMajor out c).member = NONE ==>
                CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c)) ==>
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==>
                (CL_Model_tgtMajor out c).member = NONE ==>
                Dc c = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp dR) (CL_Model_tgtMajor out c).ind) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Model_GenClassInd L (FST mpC) envC pp out dR Dc mc cvc (\(c:num) (j:num). CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp (CL_blockNestedBit pp kindsR) posR block out R) (FST (SND R)) psi c j) psi rho))))
Proof
  gen_tac >> disch_then (fn st =>
    rpt gen_tac >> disch_then (fn model => disch_then (fn ctx =>
      gen_tac >> disch_then (fn run => disch_then (fn scoped => disch_then (fn tbl =>
        rpt gen_tac >> disch_then (fn cls => disch_then (fn sel =>
          PURE_REWRITE_TAC [CL_Model_GenClassInd_def] >> rpt gen_tac >>
          irule (MATCH_MP CL_Model_tgtClassInd_of_pres st) >>
          let
            val nodes = Q.SPECL [‘FF’, ‘block’, ‘envC’, ‘envI’, ‘pp’, ‘out’, ‘mpC’, ‘dR’,
                                ‘isRecR’, ‘A’, ‘kindsR’, ‘nfsR’, ‘posR’]
                                (MATCH_MP CL_Model_genClassNodes st)
            val nodes = Q.SPEC ‘R’ (MP (MP nodes model) ctx)
            val nodes = Q.SPECL [‘Dc’, ‘mc’, ‘cvc’] (MP (MP (MP nodes run) scoped) tbl)
            val nodes = Q.SPECL [‘psi’, ‘rho’] (MP (MP nodes cls) sel)
          in
            ACCEPT_TAC (REWRITE_RULE [CL_Model_TgtNodeHex_def] nodes)
          end))))))))
QED
