Theory CL3_Verify_Inductives_BlockRecRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockRec
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Name CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ConstChecked  Verify_Inductives_BlockRecRun.lean:37 *)
Definition CL_ConstChecked_def:
  CL_ConstChecked (mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv0:CL_ConstantVal) (cv:CL_ConstantVal) <=>
    cv.name = cv0.name /\
    cv.levelParams = cv0.levelParams /\
    CL_Env_findQ env cv0.name = NONE /\
    CL_Name_nodup cv0.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    (?(stype:CL_Expr) (u:CL_Level).
       CL_inferTypeCore mode F env FF 0 cv.type = CL_Except_ok stype /\
       CL_ensureSortCore mode F env FF 0 stype = CL_Except_ok u)
End

(* Lean: ConLeche.RecTyGen  Verify_Inductives_BlockRecRun.lean:57 *)
Definition CL_RecTyGen_def:
  CL_RecTyGen (mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (ri:num)
    (rc:CL_RecShape)
    (cvRi:CL_ConstantVal)
    (nIdx:num)
    (u:CL_Level)
    (fvs:CL_Expr list)
    (concl:CL_Expr)
    (maj:CL_Expr)
    (sty:CL_Expr)
    (cv0:CL_ConstantVal) <=>
    (cv0.name = rc.cvR.name /\ cv0.levelParams = rc.cvR.levelParams) /\
    CL_ConstChecked mode FF env cv0 cvRi /\
    p.nP <= CL_BlockShape_rulePrefixAt p ri /\
    CL_BlockShape_majorIdxAt p ri = CL_BlockShape_rulePrefixAt p ri + nIdx /\
    CL_openPisAtFvars (CL_BlockShape_majorIdxAt p ri + 1) cvRi.type 0 = SOME (fvs, concl) /\
    oEL (CL_BlockShape_majorIdxAt p ri) fvs = SOME maj /\
    CL_inferTypeCore mode F env FF (CL_BlockShape_majorIdxAt p ri + 1) concl = CL_Except_ok sty /\
    CL_ensureSortCore mode F env FF (CL_BlockShape_majorIdxAt p ri + 1) sty = CL_Except_ok u /\
    (CL_blockLargeElimAllowed p nested \/
     CL_isDefEqCore mode F env FF (CL_BlockShape_majorIdxAt p ri + 1) sty (CL_Expr_sort CL_Level_zero) =
       CL_Except_ok T)
End
