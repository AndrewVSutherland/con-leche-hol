Theory CL3_Verify_BridgeDecl_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_CheckDecl_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Kernel_Inductives_ClassRead_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.checkBlockClasses (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkBlockClasses_CheckM_def:
  (CL_checkBlockClasses_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> num -> (CL_CheckError, CL_ClassRead # CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe1:CL_FEnv)
    (p:CL_BlockShape)
    (params:CL_Expr list) =
    CL_FueledM_bind (CL_unwrapOr_FueledM (CL_classRead p.nP (CL_classNPcOf p fe1) p.recs)
         (CL_CheckError_invalid
            (CL_Str
               "generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"))) (\(rd:CL_ClassRead).
    CL_FueledM_bind (CL_List_mapM_FueledM (CL_classKeyOf_FueledM p.nP params) (CL_ClassRead_classes rd)) (\(keys:CL_ClassKey list).
    CL_FueledM_bind (CL_classMajors_FueledM ops fe1 p params keys) (\(Ms:CL_TargetMajor list).
    let xdo_jp = (\(xr:unit). CL_FueledM_pure (rd, Ms)) in
    if EVERY (\(t:num). LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
         (COUNT_LIST (CL_BlockShape_k p)) then
      xdo_jp ()
    else
      CL_FueledM_bind (CL_FueledM_throw
           (CL_CheckError_invalid
              (CL_Str
                 "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"))) (\(xr:unit).
      xdo_jp xr))))
End

(* Lean: ConLeche.checkBlockClasses_datF  Verify_BridgeDecl.lean:778 *)
(* CL_FEnv_ok fe1: classMajors_datF needs it. *)
Theorem CL_checkBlockClasses_datF:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(p:CL_BlockShape) (params:CL_Expr list) (FF:num).
       CL_checkBlockClasses_FueledM (CL_fueledOpsM mode) fe1 p params FF =
         CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) fe1 p params)
Proof
  rpt strip_tac >>
  simp [CL_checkBlockClasses_CheckM_def,
        CL3_Kernel_Inductives_GenRec_1Theory.CL_checkBlockClasses_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_unwrapOr_atF, CL_mapM_atF, CL_classKeyOf_datF,
        CL_classMajors_datF, COND_RATOR, CL_Except_bind_simps] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED
