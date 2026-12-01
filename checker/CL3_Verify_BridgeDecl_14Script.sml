Theory CL3_Verify_BridgeDecl_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Inductives_BlockTail CL3_Kernel_CheckDecl_1
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.checkBlockTail (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkBlockTail_CheckM_def:
  (CL_checkBlockTail_FueledM : CL_CheckerOps_FueledM -> CL_ConstantInfo list -> CL_Env CL_BlockPass -> CL_ProjTable list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (block:CL_ConstantInfo list)
    (q:CL_Env CL_BlockPass)
    (Q:CL_ProjTable list) =
    let p = q.p in
    CL_FueledM_bind (CL_checkBlockIdxSorts_FueledM ops q.env1 p p.members) (\(xr:unit).
    let env2 = CL_consBlockCtors p.nP (CL_BlockShape_ctorGroups p) q.env1 in
    CL_FueledM_bind (CL_checkBlockRec_FueledM ops env2 p (CL_blockNestedBit p q.kinds) q.params q.tbl q.rd q.cls block) (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_FueledM_bind (CL_streamKCheck_FueledM p p.recs out) (\(xr1:unit).
    CL_FueledM_bind (CL_streamRecsCheck_FueledM ops (CL_mkFEnv (CL_consBlockRecsT p 0 out env2)) p.recs out) (\(xr2:unit).
    CL_checkBlockTables_FueledM env2 Q))))
End

(* Lean: ConLeche.checkBlockTail_datF  Verify_BridgeDecl.lean:1002 *)
Theorem CL_checkBlockTail_datF:
  !(mode:CL_CheckMode) (block:CL_ConstantInfo list) (q:CL_Env CL_BlockPass) (Q:CL_ProjTable list) (FF:num).
    CL_checkBlockTail_FueledM (CL_fueledOpsM mode) block q Q FF =
      CL_checkBlockTail_CheckM (CL_fueledOps mode FF) block q Q
Proof
  simp [CL_checkBlockTail_CheckM_def,
        CL3_Kernel_Inductives_BlockTail_1Theory.CL_checkBlockTail_CheckM_def,
        CL_FueledM_bind_def, CL_checkBlockIdxSorts_datF, CL_checkBlockRec_datF,
        CL_streamKCheck_datF, CL_streamRecsCheck_datF, CL_checkBlockTables_datF,
        CL_FEnv_ok_mkFEnv]
QED
