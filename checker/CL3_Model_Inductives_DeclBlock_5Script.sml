Theory CL3_Model_Inductives_DeclBlock_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_EnvWF CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageTables_1 CL3_Model_Inductives_BlockStageTables_2
  CL3_Model_Inductives_BlockStageTables_3 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
  CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3
  CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6
  CL3_Model_Inductives_BlockPosRun_7 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2
  CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FormersModelAt  Model_Inductives_DeclBlock.lean:108 *)
Definition CL_Model_FormersModelAt_def:
  (CL_Model_FormersModelAt : 'V CL_SetTheory_ops -> CL_Env -> CL_Name list -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_BlockData -> CL_Name list -> CL_ConstantVal list -> CL_BlockShape -> bool -> bool)
    (L:'V CL_SetTheory_ops)
    (envI:CL_Env)
    (names:CL_Name list)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (formers:CL_ConstantVal list)
    (p:CL_BlockShape)
    (isRec:bool) <=>
    ?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      (CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk)) /\
      CL_Model_LfpCover L envI (SND mk) names /\
      (!(D:'V CL_Model_LfpDatum). MEM D (SND mk) ==> MEM D (SND mpC)) /\
      (!(n:CL_Name). IS_SOME (CL_Env_findQ envI n) ==> FST mpC n = FST mk n) /\
      (!(D:'V CL_Model_LfpDatum). MEM D (SND mpC) ==> D = CL_Model_BlockData_toLfp d \/ MEM D (SND mk)) /\
      CL_Model_BlockHoleCtxFacts L envI (FST mk) d lps formers p isRec /\
      (!(psi:CL_Name -> num) (dd:num) (e:CL_Expr) (ea:CL_Term_Term).
         CL_Verify_denote (FST mk) envI psi dd e = SOME ea ==>
         CL_Verify_denote (FST mpC) envC psi dd e = SOME ea)
End

(* Lean: ConLeche.Model.RecCtxBase  Model_Inductives_DeclBlock.lean:128 *)
Definition CL_Model_RecCtxBase_def:
  (CL_Model_RecCtxBase : 'V CL_SetTheory_ops -> num -> CL_Env -> CL_Env -> CL_BlockShape -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_BlockData -> bool -> (num -> (CL_Name -> num) -> CL_Term_Term) -> CL_NestFieldKind list list list -> CL_Expr list list -> CL_NestState -> bool)
    (L:'V CL_SetTheory_ops)
    (FF:num)
    (envC:CL_Env)
    (envI:CL_Env)
    (pp:CL_BlockShape)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (dR:'V CL_Model_BlockData)
    (isRecR:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term)
    (kindsR:CL_NestFieldKind list list list)
    (nfsR:CL_Expr list list)
    (posR:CL_NestState) <=>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) pp kindsR nfsR posR /\
    envC = CL_consBlockCtors pp.nP (CL_BlockShape_ctorGroups pp) envI /\
    MAP
      (\(x:(CL_ConstantVal # num) list). MAP (\(ctor:CL_ConstantVal # num). ((FST ctor).name, SND ctor)) x)
      (CL_BlockShape_memberCtors pp) =
      MAP (\(ms:CL_MemberShape). MAP (\(c:CL_ConstantVal # num). ((FST c).name, SND c)) ms.ctors) pp.members /\
    ALL_DISTINCT (CL_BlockShape_memberNames pp) /\
    CL_Model_BlockNamesOk dR (CL_BlockShape_formers pp) /\
    CL_Model_BlockCtorsStage L FF dR (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRecR A envI /\
    CL_Model_BlockCtorsCore L envC (FST mpC) dR (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRecR
      A
      dR.k /\
    (!(c:num).
       c < LENGTH (CL_BlockShape_memberCtors pp) ==>
       oEL c (CL_BlockShape_memberCtors pp) = SOME (dR.ctorsM c)) /\
    (?(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
       dR = CL_Model_blockDataOf L pp pk uOfD ppsOf) /\
    MEM (CL_Model_BlockData_toLfp dR) (SND mpC) /\
    CL_Model_LfpCover L envC (SND mpC) [] /\
    CL_Model_FormersModelAt L envI (CL_BlockShape_memberNames pp) envC mpC dR (CL_BlockShape_lps pp)
      (CL_BlockShape_formers pp)
      pp
      isRecR /\
    CL_Model_BlockOverEnv envC (CL_BlockShape_memberNames pp) /\
    (!(g:CL_Name # (CL_ConstantVal # num) list).
       MEM g (CL_BlockShape_ctorGroups pp) ==>
       (!(c:CL_ConstantVal # num).
          MEM c (SND g) ==>
          CL_Env_findQ envI (FST c).name = NONE /\
          (!(CC:CL_Name).
             IS_SOME (CL_Model_ctorEntry CC (CL_ConstantInfo_ctorInfo (FST c) pp.nP (SND c) (FST g))) ==>
             MEM CC (CL_BlockShape_memberNames pp))))
End
