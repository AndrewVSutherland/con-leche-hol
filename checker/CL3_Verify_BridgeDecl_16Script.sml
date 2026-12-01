Theory CL3_Verify_BridgeDecl_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockTail CL_Kernel_Name_1
  CL3_Kernel_CheckDecl_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Install_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.checkBlock (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkBlock_CheckM_def:
  (CL_checkBlock_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantInfo list -> CL_BlockShape -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (block:CL_ConstantInfo list)
    (p0:CL_BlockShape) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      CL_FueledM_bind (CL_reduceMembers_FueledM ops env p0.nP p0.members) (\(ms:CL_MemberShape list).
                      CL_FueledM_bind (CL_checkBlockPass_FueledM ops env
                           (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)
                           (CL_blockIsRec p0)) (\(q:CL_Env CL_BlockPass).
                      CL_FueledM_bind (CL_unwrapOr_FueledM (CL_blockTables p0 p0.members)
                           (CL_CheckError_internal (CL_Str "direct structure: projection bodies"))) (\(Q:CL_ProjTable list).
                      CL_FueledM_bind (CL_checkBlockTail_FueledM ops block q Q) (\(xr2:unit).
                      CL_FueledM_pure (CL_Env_pushDelta env (CL_blockConstants p0) Q)))))) in
             if ~MEM CL_boolTrueName (CL_BlockShape_memberNames p0) /\
                ~MEM CL_boolFalseName (CL_BlockShape_memberNames p0) then
               xdo_jp ()
             else
               CL_FueledM_bind (CL_FueledM_throw
                    (CL_CheckError_invalid
                       [CL_Char_ofNat 100;
                        CL_Char_ofNat 105;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 101;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 101;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 58;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 102;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 109;
                        CL_Char_ofNat 105;
                        CL_Char_ofNat 108;
                        CL_Char_ofNat 121;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 96;
                        CL_Char_ofNat 66;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 108;
                        CL_Char_ofNat 96;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 110;
                        CL_Char_ofNat 115;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 117;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 39;
                        CL_Char_ofNat 115;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 110;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 109;
                        CL_Char_ofNat 101])) (\(xr1:unit).
               xdo_jp xr1)) in
    if ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p0)) /\
       ALL_DISTINCT (CL_BlockShape_memberNames p0) then
      xdo_jp ()
    else
      CL_FueledM_bind (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "direct rec: duplicate constructor"))) (\(xr:unit).
      xdo_jp xr)
End

(* Lean: ConLeche.checkBlock_datF  Verify_BridgeDecl.lean:1029 *)
Theorem CL_checkBlock_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (block:CL_ConstantInfo list) (p:CL_BlockShape) (FF:num).
    CL_checkBlock_FueledM (CL_fueledOpsM mode) env block p FF =
      CL_checkBlock_CheckM (CL_fueledOps mode FF) env block p
Proof
  rpt gen_tac >>
  simp [CL_checkBlock_CheckM_def,
        CL3_Kernel_Inductives_BlockTail_1Theory.CL_checkBlock_CheckM_def,
        LET_THM] >>
  rpt (COND_CASES_TAC >> simp []) >>
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_checkBlockPass_datF, CL_checkBlockTail_datF,
        CL_reduceMembers_datF, CL_unwrapOr_atF]
QED
