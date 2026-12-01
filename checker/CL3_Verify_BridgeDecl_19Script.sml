Theory CL3_Verify_BridgeDecl_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CL3_Kernel_CheckDecl_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkDecl_inv  Verify_BridgeDecl.lean:1261 *)
Theorem CL_checkDecl_inv:
  !(mode:CL_CheckMode) (ops:CL_CheckerOps_CheckM) (pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration).
    CL_checkDecl_CheckM mode ops pins env d = CL_Except_ok env2 ==>
    CL_checkDeclKind_CheckM ops pins env d = CL_Except_ok env2 /\ CL_basisNamesOk d
Proof
  rw [CL_checkDecl_CheckM_def, CL_Except_bind_ok, CL_Except_bind_simps] >>
  Cases_on ‘CL_basisNamesOk d’ >> gvs [CL_Except_bind_simps]
QED

(* Lean: ConLeche.checkDecl_of_kind  Verify_BridgeDecl.lean:1276 *)
Theorem CL_checkDecl_of_kind:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration).
    CL_checkDeclKind_CheckM ops pins env d = CL_Except_ok env2 ==>
    CL_basisNamesOk d ==>
    CL_checkDecl_CheckM mode ops pins env d = CL_Except_ok env2
Proof
  rw [CL_checkDecl_CheckM_def, CL_Except_bind_simps]
QED
