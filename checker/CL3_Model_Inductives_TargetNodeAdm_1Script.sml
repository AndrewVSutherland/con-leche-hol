Theory CL3_Model_Inductives_TargetNodeAdm_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_frame_ktys  Model_Inductives_TargetNodeAdm.lean:48 *)
Theorem CL_Model_posD_frame_ktys:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts ==>
    (!(p:CL_Name # CL_Expr).
       MEM p grp ==>
       CL_familyKeyCheck_CheckM ops env ctx.findQ (CL_NestCtx_hiAt ctx (LENGTH prog)) (FST p) us ds =
         CL_Except_ok ())
Proof
  rpt strip_tac >> qpat_x_assum `CL_PosD _ _ _ _ _` mp_tac >>
  simp [Once CL_PosD_cases] >> rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Model.posNodeOk_dsAnc  Model_Inductives_TargetNodeAdm.lean:58 *)
Theorem CL_Model_posNodeOk_dsAnc:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (t:CL_PosTree).
    CL_PosNodeOk ops env ctx t ==>
    (!(x:CL_Expr).
       MEM x (CL_PosTree_key t).ds ==>
       CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t))) x /\ CL_Expr_looseBVarsBounded 0 x)
Proof
  rw [CL_PosNodeOk_def] >> first_x_assum drule >> strip_tac >> gvs []
  >- (irule CL_Expr_bvarB_le >> simp [])
  >- (irule CL_Expr_bvarB_le >> simp [])
QED
