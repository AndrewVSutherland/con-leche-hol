Theory CL3_Model_Inductives_GenRecAssembly_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_ClassGenStep_1 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_UnionRec_1 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClassRows_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_GenRecAssembly_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenRecCtx  Model_Inductives_GenRecAssembly.lean:113 *)
Definition CL_Model_GenRecCtx_def:
  CL_Model_GenRecCtx (L:'V CL_SetTheory_ops) (FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env)
    (pp:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (dR:'V CL_Model_BlockData)
    (isRecR:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term)
    (kindsR:CL_NestFieldKind list list list)
    (nfsR:CL_Expr list list)
    (posR:CL_NestState) <=>
    CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) envI (CL_Env_findQ envI) pp kindsR nfsR posR /\
    envC = CL_consBlockCtors pp.nP (CL_BlockShape_ctorGroups pp) envI /\
    MAP (MAP (\(ctor:CL_ConstantVal # num). ((FST ctor).name, SND ctor))) (CL_BlockShape_memberCtors pp) =
      MAP (\(ms:CL_MemberShape). MAP (\(c:CL_ConstantVal # num). ((FST c).name, SND c)) ms.ctors) pp.members /\
    ALL_DISTINCT (CL_BlockShape_memberNames pp) /\
    CL_Model_BlockNamesOk dR (CL_BlockShape_formers pp) /\
    CL_Model_BlockCtorsStage L FF dR (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRecR A envI /\
    CL_Model_BlockCtorsCore L envC (FST mpC) dR (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRecR A dR.k /\
    (!(c:num). c < LENGTH (CL_BlockShape_memberCtors pp) ==> oEL c (CL_BlockShape_memberCtors pp) = SOME (dR.ctorsM c)) /\
    (?(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num)
       (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
       dR = CL_Model_blockDataOf L pp pk uOfD ppsOf) /\
    MEM (CL_Model_BlockData_toLfp dR) (SND mpC) /\
    CL_Model_LfpCover L envC (SND mpC) [] /\
    CL_Model_FormersModelAt L envI (CL_BlockShape_memberNames pp) envC mpC dR (CL_BlockShape_lps pp)
      (CL_BlockShape_formers pp) pp isRecR /\
    CL_Model_BlockOverEnv envC (CL_BlockShape_memberNames pp) /\
    (* the generated stage's run: its seeds walked at `envI`, continuing the positivity run's state *)
    (?(cvRis:CL_ConstantVal list) (rd:CL_ClassRead) (ctx:CL_NestCtx) (holes:CL_Expr list) (keys:CL_ClassKey list)
       (Ms0:CL_TargetMajor list) (st:CL_NestState) (Ms:CL_TargetMajor list) (ctors:CL_ClassCtor list list)
       (formerTysC:CL_Expr list) (pre:CL_Expr list) (cvGs:CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp
         (CL_blockNestedBit pp kindsR) posR block out cvRis rd ctx holes keys Ms0 st Ms ctors formerTysC pre cvGs) /\
    (!(g:CL_Name # (CL_ConstantVal # num) list). MEM g (CL_BlockShape_ctorGroups pp) ==>
       !(c:CL_ConstantVal # num). MEM c (SND g) ==>
         CL_Env_findQ envI (FST c).name = NONE /\
         !(CC:CL_Name).
           IS_SOME (CL_Model_ctorEntry CC (CL_ConstantInfo_ctorInfo (FST c) pp.nP (SND c) (FST g))) ==>
           MEM CC (CL_BlockShape_memberNames pp))
End

(* Lean: ConLeche.Model.GenClassInd  Model_Inductives_GenRecAssembly.lean:150 *)
Definition CL_Model_GenClassInd_def:
  (CL_Model_GenClassInd : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> (num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list) -> (CL_Name -> num) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list)
    (psi:CL_Name -> num)
    (rho:num -> 'V) <=>
    CL_Model_TgtClassIndG L envC acval p out d Dc mc cvc psi rho
      (CL_Model_genCallT L (CL_Model_tgtClsTup L d Dc mc cvc p out psi) rho ihd)
End
