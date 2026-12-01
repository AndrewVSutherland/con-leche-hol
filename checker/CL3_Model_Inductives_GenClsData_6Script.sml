Theory CL3_Model_Inductives_GenClsData_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Env CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT_Semantics_WellDenoted CLT_Model_Env_Laws
  CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_LfpTuple CLT_Verify_Level
  CLT_Kernel_ExprOps CLT_Verify_Denote CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_2
  CL3_Model_Inductives_GenRecPreRun_3 CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_5
  CL3_Model_Inductives_GenRecPreRun_6 CL3_Model_Inductives_GenRecPreRun_7 CL3_Model_Inductives_GenRecPreRun_8
  CL3_Model_Inductives_GenRecPreRun_9 CL3_Model_Inductives_GenRecPreRun_10 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_TargetGraph_1 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Model_Inductives_TargetOutRow_1 CL3_Model_Inductives_TargetOutRow_2 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_4 CL3_Model_Inductives_FixKit_5
  CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
  CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11
  CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14
  CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17
  CL3_Model_Inductives_FixKit_18 CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2
  CL3_Model_Inductives_BlockDeclRun_3 CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_BlockRuleFit_1
  CL3_Model_Inductives_BlockRuleFit_2 CL3_Model_Inductives_BlockRuleFit_3 CL3_Model_Inductives_BlockRuleFit_4
  CL3_Model_Inductives_BlockRuleFit_5 CL3_Model_Inductives_BlockRuleFit_6 CL3_Model_Inductives_BlockRuleFit_7
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3
  CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockAssembly_1
  CL3_Model_Inductives_BlockAssembly_2 CL3_Model_Inductives_BlockAssembly_3
  CL3_Model_Inductives_BlockAssembly_4 CL3_Model_Inductives_BlockAssembly_5
  CL3_Model_Inductives_BlockAssembly_6 CL3_Model_Inductives_BlockAssembly_7
  CL3_Model_Inductives_BlockAssembly_8 CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Inductives_GenRecPre_1
  CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4
  CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6 CL3_Model_Inductives_GenRecPre_7
  CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9 CL3_Model_Inductives_GenRecPre_10
  CL3_Model_Inductives_GenRecPre_11 CL3_Model_Inductives_GenRecPre_12 CL3_Model_Inductives_GenRecPre_13
  CL3_Model_Inductives_GenRecPre_14 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_BlockRecPreHpre_1 CL3_Model_Inductives_BlockRecPreHpre_2
  CL3_Model_Inductives_BlockRecPreHpre_3 CL3_Kernel_Inductives_BlockShape_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_10
  CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_16
  CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18 CL3_Model_Inductives_GenRecRules_19
  CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_22
  CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_GenRecRules_24 CL3_Model_Inductives_GenRecRules_25
  CL3_Model_Inductives_GenRecRules_26 CL3_Model_Inductives_GenRecRules_27 CL3_Model_Inductives_GenRecRules_28
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_GenClsData_1 CL3_Model_Inductives_GenClsData_2 CL3_Model_Inductives_GenClsData_3
  CL3_Model_Inductives_GenClsData_4 CL3_Model_Inductives_GenClsData_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  fun run_lemma th =
    first_assum (fn h => mp_tac (MATCH_MP (Q.SPEC `R` (Q.SPECL
          [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`] th)) h));
  fun set_lemma th = first_assum (fn h => mp_tac (MATCH_MP (Q.SPEC `L` th) h));
  val resolve = rpt (impl_tac THEN1 (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC)));
  fun model_lemma args th = set_lemma th >> disch_then (qspecl_then args mp_tac) >> resolve;
  val env_lemma = model_lemma [`envC`,`mpC`];
  val frame_lemma = model_lemma [`FF`,`envC`,`pp`,`out`,`mpC`];
  val cls_args = [`d`,`Dc`,`mc`,`cvc`];
  val cls_common = [`pp`,`out`,`psi`];
  fun cls_at th args tail = set_lemma th >>
    disch_then (qspecl_then args mp_tac) >> resolve >> disch_then tail;
  val cls_tup = cls_at CL_Model_tgtClsTup_mem (cls_args @ cls_common @ [`j`]);
  fun cls_other th = cls_at th
    (cls_args @ [`FST mpC`,`envC`] @ cls_common @ [`rho`,`j`]);
  fun proj def n = (fn th => List.nth (CONJUNCTS (PURE_REWRITE_RULE [def] th),n));
  fun stage n args = qpat_assum `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`
    (qspecl_then args mp_tac o proj CL_Model_BlockCtorsStage_def n);
  fun at_model n args = qpat_assum `CL_Model_BlockModelAt _ _ _ _ _`
    (qspecl_then args mp_tac o proj CL_Model_BlockModelAt_def n);
in
(* Lean: ConLeche.Model.genRows3_mem  Model_Inductives_GenClsData.lean:589 *)
Theorem CL_Model_genRows3_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list)
       (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
       (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
       (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num)
            (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (isRec:bool)
            (A:num -> (CL_Name -> num) -> CL_Term_Term) (envI':CL_Env).
             d = CL_Model_blockDataOf L pp pk uOfD ppsOf ==>
             CL_Model_BlockNamesOk d (CL_BlockShape_formers pp) ==>
             CL_Model_BlockCtorsStage L FF d (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRec A envI' ==>
             CL_Model_BlockCtorsCore L envC (FST mpC) d (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRec A d.k ==>
             MEM (CL_Model_BlockData_toLfp d) (SND mpC) ==>
             MAP (\(x:(CL_ConstantVal # num) list). MAP (\(ctor:CL_ConstantVal # num). ((FST ctor).name, SND ctor)) x)
               (CL_BlockShape_memberCtors pp) =
             MAP (\(ms:CL_MemberShape). MAP (\(c:CL_ConstantVal # num). ((FST c).name, SND c)) ms.ctors)
               (CL_BlockShape_members pp) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_GenClsSplit L envC pp out mpC d Dc mc cvc psi rho) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_GenClsDec L envC pp out mpC d Dc mc cvc psi rho) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_GenClsDecInv L envC pp out mpC d Dc mc cvc psi rho) ==>
             (!(phi:CL_Name -> num) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j (CL_tgtRs out) = SOME r ==>
                (!(t:num).
                   (CL_Model_tgtMajor out j).member = SOME t ==>
                   (!(i:num) (ctor:CL_ConstantVal # num).
                      oEL i (SND (SND (SND r))) = SOME ctor ==>
                      (!(rl:CL_RecRule).
                         rl.fire = CL_RecRuleFire_plain ==>
                         CL_Model_BlockRuleRows3 L envC mpC pp (CL_tgtMajorsOf out j).nPc (CL_tgtRs out)
                           (\(psi:CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi)
                           (\(psi:CL_Name -> num). CL_Model_tgtFdomsAV pp out (FST mpC) envC psi)
                           (\(psi:CL_Name -> num). CL_Model_tgtEsAV pp out (FST mpC) envC psi)
                           (\(psi:CL_Name -> num). CL_Model_tgtMkAV pp out (FST mpC) envC psi)
                           (\(psi:CL_Name -> num). CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psi)
                           phi j i r ctor rl)))))))
Proof
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  PURE_REWRITE_TAC [CL_Model_BlockRuleRows3_def] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  `j < LENGTH (CL_tgtRs out) /\ i < LENGTH (SND (SND (SND r)))` by
    fs [oEL_EQ_EL] >>
  `i < CL_Model_blockRecNCt (CL_tgtRs out) j` by
    (drule CL_Model_blockRecNCt_ge >> metis_tac [LESS_LESS_EQ_TRANS]) >>
  run_lemma CL_Model_genRun_recTgt >> disch_then (qspecl_then [`j`,`t`] mp_tac) >>
  resolve >> disch_tac >>
  run_lemma CL_Model_genRun_at >> disch_then (qspec_then `j` mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  run_lemma CL_Model_genRun_cls_lt >> disch_then (qspec_then `j` mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (fn th => qpat_assum `CL_Model_genClsOf _ j = cls`
    (fn eq => assume_tac (REWRITE_RULE [eq] th))) >>
  run_lemma CL_Model_genRun_class >> disch_then (qspec_then `cls` mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  run_lemma CL_Model_genRun_member >> disch_then (qspecl_then [`cls`,`t`] mp_tac) >>
  impl_tac >- metis_tac [] >>
  strip_tac >>
  `CL_Model_tgtMajor out j = M0 with nfs := nfs` by
    fs [CL_List_getD_def, CL_Option_getD_def, CL_TargetMajor_component_equality] >>
  `M0.member = SOME t` by
    (qpat_assum `CL_Model_tgtMajor out j = M0 with nfs := nfs` (fn eq =>
       qpat_assum `(CL_Model_tgtMajor out j).member = SOME t`
         (mp_tac o REWRITE_RULE [eq])) >> simp []) >>
  `oEL t (CL_BlockShape_memberCtors pp) = SOME M0.ctors /\ M0.nPc = pp.nP` by
    (qpat_x_assum `CL_ClassMajorRun _ _ _ _ _ _ _ _` mp_tac >>
     simp [CL_ClassMajorRun_def] >> strip_tac >>
     drule CL_targetMajorOf_run >> strip_tac >>
     drule CL_TargetMajorRun_member_facts >> simp []) >>
  `(CL_tgtMajorsOf out j).nPc = pp.nP` by
    (PURE_REWRITE_TAC [CL_tgtMajorsOf_def, GSYM CL_Model_tgtMajor_def] >>
     qpat_assum `CL_Model_tgtMajor out j = M0 with nfs := nfs` (fn th => PURE_REWRITE_TAC [th]) >> simp []) >>
  `oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor` by
    (drule CL_Model_tgtRs_ctors >> disch_then (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp []) >>
  `d.ctorsM t = M0.ctors /\ t < d.k /\ d.nP = pp.nP /\
   (!psi. CL_Model_BlockData_w d psi = CL_Level_eval psi pp.resSort) /\ d.large = pp.large` by
    fs [CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def,
        CL_Model_blockDataPre_def, CL_Model_BlockData_w_def,
        CL_List_getD_def, CL_Option_getD_def] >>
  `oEL i (d.ctorsM t) = SOME ctor` by
    (qpat_assum `d.ctorsM t = M0.ctors` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `CL_Model_tgtMajor out j = M0 with nfs := nfs` (fn eq =>
       qpat_assum `oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor` (mp_tac o PURE_REWRITE_RULE [eq])) >> simp []) >>
  `0 < d.k /\ t < CL_Model_BlockData_N d /\ i < LENGTH (d.ctorsM t)` by
    (conj_tac >- (qpat_x_assum `t < d.k` mp_tac >> decide_tac) >>
     conj_tac >- (PURE_REWRITE_TAC [CL_Model_BlockData_N_def] >>
                  qpat_x_assum `t < d.k` mp_tac >> decide_tac) >>
     qpat_assum `oEL i (d.ctorsM t) = SOME ctor` (mp_tac o REWRITE_RULE [oEL_EQ_EL]) >> simp []) >>
  `CL_Model_BlockModelAt L envC (FST mpC) d.memberNames d` by
    (qpat_x_assum `d = _` SUBST_ALL_TAC >>
     model_lemma [`envC`,`envI'`,`pp`,`mpC`] CL_Model_blockModelAt_seam >>
     disch_then (qspecl_then [`FF`,`isRec`,`A`,`pk`,`uOfD`,`ppsOf`,`CL_tgtRs out`] mp_tac) >>
     resolve >> simp []) >>
  `CL_Model_BlockCtorFacts L envC (FST mpC) d (CL_BlockShape_lps pp) t i ctor` by
    (qpat_x_assum `CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_BlockCtorsCore_def, CL_Model_BlockCtorFacts_def] >>
     metis_tac []) >>
  qpat_x_assum `d = _` (K ALL_TAC) >>
  qpat_x_assum `(CL_tgtMajorsOf out j).nPc = pp.nP` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th]) >> PURE_REWRITE_TAC [th]) >>
  qpat_assum `CL_Model_EnvModel L envC (FST mpC) /\ _` (assume_tac o CONJUNCT1) >>
  qabbrev_tac `psi = CL_Level_substFn phi (FST r).levelParams us` >>
  qabbrev_tac `psij = CL_Level_substFn phi (FST ctor).levelParams usj` >>
  qabbrev_tac `tyC = CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psij` >>
  qabbrev_tac `maj = CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys` >>
  `!q. MEM q (FST ctor).levelParams ==> psij q = psi q` by
    (qunabbrev_tac `psij` >> qunabbrev_tac `psi` >>
     qspecl_then [`pp.nP`,`phi`,`(FST ctor).levelParams`,`(FST r).levelParams`,
       `us`,`usj`,`rl`,`CL_BlockShape_rulePrefixAt pp j`] mp_tac CL_Model_blockRuleLevelAgree >>
     simp [] >> metis_tac []) >>
  `CL_Env_findQ envC (FST ctor).name =
    SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d t))` by
      fs [CL_Model_BlockCtorFacts_def] >>
  `CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME tyC` by
    (qunabbrev_tac `tyC` >>
     simp [CL_Model_blockRecCtorTy_def, CL_List_getD_def, CL_Option_getD_def] >>
     qpat_x_assum `CL_Model_BlockCtorFacts _ _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_BlockCtorFacts_def, CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >>
     metis_tac []) >>
  `!sigma. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) sigma <=>
     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF t i psi))) sigma` by
    (gen_tac >> simp [CL_Model_BlockData_params_def] >>
     stage 11 [`0`] >> resolve >> disch_then (qspecl_then [`psi`,`sigma`] mp_tac) >>
     resolve >> disch_tac >>
     stage 11 [`t`] >> resolve >> disch_then (qspecl_then [`psi`,`sigma`] mp_tac) >> disch_tac >>
     stage 15 [`t`] >> resolve >> disch_then (qspecl_then [`i`,`ctor`] mp_tac) >> resolve >>
     disch_then (mp_tac o Q.SPECL [`psi`,`sigma`] o CONJUNCT1) >> metis_tac []) >>
  `LENGTH (CL_Model_BlockData_params d psi) = d.nP` by
    (stage 12 [`0`,`psi`] >> resolve >>
     simp [CL_Model_BlockData_params_def, LENGTH_TAKE_EQ]) >>
  env_lemma CL_Model_blockRuleCtorFit_run >>
  disch_then (qspecl_then [`CL_BlockShape_lps pp`,`d`,`t`,`i`,`ctor`] mp_tac) >>
  resolve >> disch_then (qspecl_then [`psi`,`psij`] mp_tac) >> resolve >>
  disch_then (qspecl_then [`rho`,`ys`,`tyC`,`restC`] mp_tac) >> resolve >> strip_tac >>
  frame_lemma CL_Model_genRow3_frame >> resolve >>
  disch_then (qspecl_then [`j`,`r`] mp_tac) >> resolve >>
  disch_then (qspecl_then [`psi`,`rho`,`xs`,`maj`,`restR`] mp_tac) >> resolve >> strip_tac >>
  qabbrev_tac `pre = MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt pp j) xs)` >>
  qabbrev_tac `ids = MAP (CL_Semantics_interp L rho) (DROP (CL_BlockShape_rulePrefixAt pp j) xs)` >>
  qabbrev_tac `x = CL_Semantics_interp L rho maj` >>
  qabbrev_tac `ps = TAKE d.nP pre` >>
  qabbrev_tac `rhop = CL_Semantics_consList ps rho` >>
  `IS_SOME (CL_Model_tgtMajor out j).member` by simp [] >>
  qpat_assum `!psi rho. CL_Model_GenClsSplit _ _ _ _ _ _ _ _ _ psi rho`
    (qspecl_then [`psi`,`rho`] mp_tac) >>
  rewrite_tac [CL_Model_GenClsSplit_def] >>
  disch_then (qspec_then `j` mp_tac) >> resolve >>
  disch_then (qspecl_then [`pre`,`ids`,`x`] mp_tac) >> resolve >> strip_tac >>
  `L.Mem (CL_Model_BlockData_tup L d psi t ids)
     (CL_Model_blockRecIs L d psi rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi)
       (CL_BlockShape_recTgtAt pp) pre j)` by
    (cls_tup (qspec_then `ids` assume_tac) >>
     cls_other CL_Model_tgtClsIs_mem (qspec_then `pre` assume_tac) >>
     qpat_x_assum `L.Mem (CL_Model_tgtClsTup L d Dc mc cvc pp out psi j ids) _` mp_tac >>
     simp []) >>
  `CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ps` by
    (qunabbrev_tac `ps` >>
     metis_tac [CL_Model_blockRecIs_fits]) >>
  `L.Mem (CL_Model_BlockData_tup L d psi t ids) (CL_Model_BlockData_idx L d psi rhop t)` by
    (qunabbrev_tac `rhop` >> qunabbrev_tac `ps` >>
     set_lemma CL_Model_blockRecIs_pos >>
     disch_then (qspecl_then [`d`,`psi`,`rho`,
       `CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi`,
       `CL_BlockShape_recTgtAt pp`,`pre`,`j`] mp_tac) >> resolve >>
     disch_then (fn eq => qpat_x_assum `L.Mem _ (CL_Model_blockRecIs _ _ _ _ _ _ _ _)`
       (mp_tac o PURE_REWRITE_RULE [eq])) >> simp []) >>
  `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop` by
    (qunabbrev_tac `rhop` >> metis_tac [CL_Model_BlockData_satOfSpine]) >>
  `CL_Semantics_SpineFit L rhop (CL_Model_BlockData_IdsM d t psi) ids` by
    (cls_tup (qspec_then `ids` assume_tac) >>
     qpat_x_assum `L.Mem _ (CL_Model_BlockData_idx _ _ _ _ _)` mp_tac >>
     simp [CL_Model_BlockData_idx_def, CL_Model_BlockData_tup_def] >>
     strip_tac >> set_lemma CL_Semantics_mem_idxSet_elim >>
     disch_then (qspecl_then [`d.uM t psi`,`rhop`,`CL_Model_BlockData_IdsM d t psi`,
       `CL_Semantics_tupW L (d.uM t psi) ids`] mp_tac) >> resolve >> strip_tac >>
     `CL_Semantics_IdxOk L (d.uM t psi) rhop (CL_Model_BlockData_IdsM d t psi)` by
       (at_model 1 [`psi`,`rhop`] >> resolve >> disch_then (qspec_then `t` mp_tac) >> simp []) >>
     `LENGTH (CL_Model_BlockData_IdsM d t psi) = CL_Model_BlockData_nIdxAt d t` by
       (stage 13 [`t`] >> resolve >> disch_then (qspec_then `psi` mp_tac) >> simp []) >>
     set_lemma CL_Semantics_isOfW_tupW >>
     disch_then (qspecl_then [`d.uM t psi`,`rhop`,`CL_Model_BlockData_IdsM d t psi`] mp_tac) >>
     resolve >> disch_then drule >> strip_tac >>
     qspecl_then (cls_args @ cls_common @ [`j`]) mp_tac CL_Model_tgtClsU_mem >> resolve >> disch_tac >>
     qspecl_then [`d`,`pp`,`out`,`j`] mp_tac CL_Model_tgtClsNIdx_mem >> resolve >> disch_tac >>
     `ids = is` by
       (qpat_assum `CL_Model_tgtClsU _ _ _ _ _ _ _ _ = _` (fn ueq =>
        qpat_assum `CL_Model_tgtClsNIdx _ _ _ _ = _` (fn neq =>
        qpat_assum `CL_Model_tgtClsTup _ _ _ _ _ _ _ _ _ _ = _` (fn teq =>
        qpat_assum `CL_BlockShape_recTgtAt pp j = t` (fn req =>
        qpat_assum `LENGTH (CL_Model_BlockData_IdsM d t psi) = _` (fn len =>
        qpat_assum `CL_Semantics_tupW L (d.uM t psi) ids = _` (fn ieq =>
        qpat_assum `CL_Semantics_isOfW L (CL_Model_tgtClsU _ _ _ _ _ _ _ _) _ _ = ids`
          (mp_tac o PURE_REWRITE_RULE [ueq,neq,teq,req,GSYM len,CL_Model_BlockData_tup_def,ieq]))))))) >>
        simp []) >> fs []) >>
  `L.Mem x (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho
      (FST mpC (CL_Model_BlockData_memberName d t) psi)) (ps ++ ids))` by
    (`FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho
      (FST mpC (CL_Model_BlockData_memberName d t) psi)) (ps ++ ids) =
       CL_SetTheory_app L
         (CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
           (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop) t)
         (CL_Model_BlockData_tup L d psi t ids)` by
      (qunabbrev_tac `rhop` >> at_model 5 [`t`] >> resolve >>
       disch_then (qspecl_then [`psi`,`rho`,`ps`,`ids`] mp_tac) >> simp []) >>
     cls_tup (qspec_then `ids` assume_tac) >>
     cls_other CL_Model_tgtClsCr_mem (qspec_then `pre` assume_tac) >>
     qpat_x_assum `L.Mem x (CL_SetTheory_app L (CL_Model_tgtClsCr _ _ _ _ _ _ _ _ _ _ _ _ _) _)` mp_tac >>
     simp [CL_Model_blockRecCr_def, Abbr `rhop`, Abbr `ps`]) >>
  `x = d.inj psi t i (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))` by
    (qunabbrev_tac `x` >> qunabbrev_tac `maj` >>
     env_lemma CL_Model_blockCtorMajor_value >>
     disch_then (qspecl_then [`d.memberNames`,`d`,`CL_Model_BlockData_memberName d t`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`t`,`i`,`ctor`] mp_tac) >>
     resolve >> disch_then (qspecl_then [`psi`,`psij`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`rho`,`ys`] mp_tac) >> resolve >> simp []) >>
  `CL_Model_BlockData_w d psi = 0 ==> d.large /\ LENGTH (d.ctorsM t) <= 1` by
    (strip_tac >> run_lemma CL_Model_genCount >>
     disch_then (qspec_then `psi` mp_tac) >> resolve >> strip_tac >>
     `LENGTH M0.ctors = LENGTH ms.ctors` by
       (qpat_x_assum `MAP _ (CL_BlockShape_memberCtors pp) = MAP _ pp.members`
          (mp_tac o AP_TERM ``oEL t : (CL_Name # num) list list -> (CL_Name # num) list option``) >>
        fs [oEL_EQ_EL, oEL_THM, EL_MAP] >>
        disch_then (mp_tac o AP_TERM ``LENGTH : (CL_Name # num) list -> num``) >> simp []) >>
     `MEM ms pp.members` by (fs [oEL_EQ_EL] >> metis_tac [EL_MEM]) >>
     drule CL_Model_numCtorsOf_ge_of_mem >> strip_tac >>
     conj_tac >- metis_tac [] >> fs [CL_BlockShape_numCtors_def] >> metis_tac [LESS_EQ_TRANS]) >>
  `(CL_Model_BlockData_w d psi = 0 ==>
    MAP (CL_Semantics_interp L
      (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))
        (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)))
      (CL_List_getD (CL_Model_BlockData_Ess d t psi) i []) = ids)` by
    (strip_tac >>
     `x = CL_SetTheory_pt L` by
       (at_model 9 [`psi`] >> resolve >>
        disch_then (qspecl_then [`t`,`i`,`MAP (CL_Semantics_interp L rho) (DROP d.nP ys)`] mp_tac) >> simp []) >>
     `CL_BlockShape_rulePrefixAt pp j <= CL_BlockShape_majorIdxAt pp j` by
       (qspecl_then [`envC`,`pp`,`CL_tgtRs out`,`FF`] mp_tac CL_Model_blockRecHrPle >> simp []) >>
     `CL_List_getD (CL_Model_BlockData_Ess d t psi) i [] = d.esF t i psi` by
       (simp [CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >>
        metis_tac [CL_Model_essOfR_fixCtorDataList_getD]) >>
     `LENGTH (d.esF t i psi) = CL_BlockShape_majorIdxAt pp j - CL_BlockShape_rulePrefixAt pp j` by
       (`CL_Semantics_SpineFit L
          (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
          (CL_Model_BlockData_IdsM d t psi)
          (MAP (CL_Semantics_interp L
             (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))
               (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)))
             (CL_List_getD (CL_Model_BlockData_Ess d t psi) i []))` by
          (`CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
              (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)` by
              metis_tac [CL_Model_BlockData_satOfSpine] >>
           at_model 7 [`psi`,`CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho`] >> resolve >>
           disch_then (qspec_then `t` mp_tac) >> resolve >> disch_then (qspec_then `i` mp_tac) >> resolve >>
           disch_then (qspec_then `MAP (CL_Semantics_interp L rho) (DROP d.nP ys)` mp_tac) >> simp []) >>
        `LENGTH ids = LENGTH (CL_Model_BlockData_IdsM d t psi)` by
           metis_tac [CL_Semantics_SpineFit_length_eq] >>
        `LENGTH (d.esF t i psi) = LENGTH (CL_Model_BlockData_IdsM d t psi)` by
           metis_tac [CL_Semantics_SpineFit_length_eq, LENGTH_MAP] >>
        qpat_assum `LENGTH (d.esF t i psi) = _` (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_assum `LENGTH ids = LENGTH (CL_Model_BlockData_IdsM d t psi)`
          (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        qunabbrev_tac `ids` >> PURE_REWRITE_TAC [LENGTH_DROP, LENGTH_MAP] >>
        qpat_assum `LENGTH xs = CL_BlockShape_majorIdxAt pp j` (fn th => REWRITE_TAC [th])) >>
     `CL_Model_IotaIndexPin L rho restC d.nP (CL_BlockShape_majorIdxAt pp j)
           (CL_BlockShape_rulePrefixAt pp j) xs` by
        (qpat_assum `x = CL_SetTheory_pt L ==> CL_Model_IotaIndexPin _ _ _ _ _ _ _` mp_tac >> simp []) >>
     env_lemma CL_Model_blockRuleIdxPin_run >>
     disch_then (qspecl_then [`CL_BlockShape_lps pp`,`d`,`t`,`i`,`ctor`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`psi`,`psij`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`rho`,`ys`,`xs`,`tyC`,`restC`,`CL_BlockShape_majorIdxAt pp j`,
       `CL_BlockShape_rulePrefixAt pp j`] mp_tac) >> resolve >> simp [Abbr `ids`]) >>
  `CL_Model_BlockData_w d psi = 0 ==> d.large` by metis_tac [] >>
  `CL_Model_BlockData_w d psi = 0 ==> LENGTH (d.ctorsM t) <= 1` by metis_tac [] >>
  `CL_Model_BlockData_DeclaredFit L d psi rhop (CL_Model_BlockData_tup L d psi t ids) t i
     (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))` by
    (qunabbrev_tac `rhop` >> env_lemma CL_Model_blockRuleDeclaredFit_any >>
     disch_then (qspecl_then [`d.memberNames`,`CL_BlockShape_lps pp`,`d`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`t`,`i`,`ctor`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`psi`,`psij`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`rho`,`ps`,`ids`,`ys`] mp_tac) >>
     `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys))
        (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho
           (FST mpC (CL_Model_BlockData_memberName d t) psi)) (ps ++ ids))` by
       (qunabbrev_tac `x` >> qunabbrev_tac `maj` >> first_assum ACCEPT_TAC) >> resolve >> simp []) >>
  `CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho pre j
     (CL_Model_tgtClsTup L d Dc mc cvc pp out psi j ids) i
     (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))` by
    (cls_other CL_Model_tgtClsFit_mem
       (qspecl_then [`pre`,`CL_Model_tgtClsTup L d Dc mc cvc pp out psi j ids`,`i`,
         `MAP (CL_Semantics_interp L rho) (DROP d.nP ys)`] (fn th => PURE_REWRITE_TAC [th])) >>
     cls_tup (qspec_then `ids` (fn th => PURE_REWRITE_TAC [th])) >>
     set_lemma CL_Model_blockHoleFitRel_iff >>
     disch_then (qspecl_then [`envC`,`FST mpC`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`d.memberNames`,`d`] mp_tac) >> resolve >>
     disch_then (qspecl_then [`psi`,`rho`,`CL_BlockShape_recTgtAt pp`,`pre`,`j`,
       `CL_Model_BlockData_tup L d psi t ids`,`i`,
       `MAP (CL_Semantics_interp L rho) (DROP d.nP ys)`] mp_tac) >>
     qunabbrev_tac `rhop` >> qunabbrev_tac `ps` >>
     qpat_assum `CL_BlockShape_recTgtAt pp j = t` (fn th => PURE_REWRITE_TAC [th]) >>
     resolve >> disch_then (fn th => PURE_REWRITE_TAC [th, CL_Model_blockDeclaredFitRel_def]) >>
     qpat_assum `CL_BlockShape_recTgtAt pp j = t` (fn th => PURE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  `x = CL_Model_tgtClsInj d Dc mc cvc pp out psi j i
          (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))` by
    simp [CL_Model_tgtClsInj_mem] >>
  model_lemma [`envC`,`pp`,`out`,`mpC`] CL_Model_genRow3_core >>
  disch_then (qspecl_then [`d`,`Dc`,`mc`,`cvc`,`psi`,`rho`] mp_tac) >> resolve >>
  disch_then (qspecl_then [`j`,`i`] mp_tac) >> resolve >>
  disch_then (qspecl_then [`pre`,`ids`,`MAP (CL_Semantics_interp L rho) (DROP d.nP ys)`,`x`] mp_tac) >>
  resolve >> simp []
QED
end
