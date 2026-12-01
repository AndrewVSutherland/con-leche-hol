Theory CL3_Verify_Inductives_PosDerivFun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosDerivFun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.posD_fun  Verify_Inductives_PosDerivFun.lean:38 *)
Theorem CL_posD_fun:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (j:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx j ts ==> CL_PosJ_Fun ops env ctx j
Proof
  ntac 3 gen_tac >>
  ho_match_mp_tac CL_PosD_ind >>
  simp [CL_PosJ_Fun_def] >> rpt strip_tac >>
  qpat_x_assum `CL_PosD _ _ _ _ _` mp_tac >>
  simp [Once CL_PosD_cases] >>
  strip_tac >> gvs [CL_Expr_getAppFn_def] >>
  rpt (first_x_assum (fn ih => drule_then strip_assume_tac ih)) >>
  gvs []
QED
