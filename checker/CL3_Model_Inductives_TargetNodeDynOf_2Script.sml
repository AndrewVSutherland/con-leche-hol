Theory CL3_Model_Inductives_TargetNodeDynOf_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_TargetNodeDynOf_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_frame_full  Model_Inductives_TargetNodeDynOf.lean:138 *)
Theorem CL_Model_posD_frame_full:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts ==>
    ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
    MAP (\(x:CL_Name # CL_Expr). FST x) grp =
      FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
        CL_nestFrameMates ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) /\
    (?(ctors:(CL_ConstantVal # num) list).
       CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors /\
       CL_PosD ops env ctx
         (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
            (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
            us
            ds
            (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
            (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
            ctors)
         ts)
Proof
  simp [Once CL_PosD_cases] >> metis_tac []
QED
