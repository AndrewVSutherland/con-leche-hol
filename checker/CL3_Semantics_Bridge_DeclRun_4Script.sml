Theory CL3_Semantics_Bridge_DeclRun_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env CLT_Kernel_Expr
  CL3_Kernel_CheckDecl_1 CL3_Semantics_DeclRun_1 CL3_Semantics_Bridge_Decl_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_19 CL3_Kernel_CheckerBase_1
  CL3_Semantics_Bridge_DeclRun_1 CL3_Semantics_Bridge_DeclRun_2 CL3_Semantics_Bridge_DeclRun_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.checkDeclRun_of  Semantics_Bridge_DeclRun.lean:432 *)
Theorem CL_Semantics_checkDeclRun_of:
  !(pins:CL_NatOpPinSet list) (FF:num) (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool) (env:CL_Env) (env2:CL_Env).
    (!(block:CL_ConstantInfo list) (nP:num).
       CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env
         (CL_Declaration_indDecl block nP) =
         CL_Except_ok env2 ==>
       Ind block nP env2) ==>
    (!(d:CL_Declaration).
       CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins env d =
         CL_Except_ok env2 ==>
       CL_Semantics_DeclRun FF Ind env d env2)
Proof
  rpt strip_tac >> drule_then strip_assume_tac CL_checkDecl_inv >>
  simp [CL_Semantics_DeclRun_def] >>
  Cases_on `d` >> simp [CL_Semantics_DeclKindRun_def]
  >~ [`CL_Semantics_DeclQuotRun _ _ _ _`] >-
    (fs [CL_checkDeclKind_CheckM_def] >>
     metis_tac [CL_Semantics_declQuotRunOf])
  >> metis_tac [CL_Semantics_declDefnRun_of, CL_Semantics_declThmRun_of,
                CL_Semantics_declOpaqueRun_of, CL_Semantics_declAxiomRun_of]
QED
