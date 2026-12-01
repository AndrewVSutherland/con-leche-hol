Theory CL3_Verify_BridgeDecl_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_ExprOps CLT_Kernel_ExprOps
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.classKeyOf_datF  Verify_BridgeDecl.lean:771 *)
Theorem CL_classKeyOf_datF:
  !(nP:num) (params:CL_Expr list) (k:CL_ClassKey) (FF:num).
    CL_classKeyOf_FueledM nP params k FF = CL_classKeyOf_CheckM nP params k
Proof
  rw [CL_classKeyOf_FueledM_def, CL_classKeyOf_CheckM_def,
      CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def]
QED
