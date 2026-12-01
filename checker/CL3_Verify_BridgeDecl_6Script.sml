Theory CL3_Verify_BridgeDecl_6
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
  CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: List.mapM.loop at Except and at FueledM, and List.mapM at FueledM (no HOL constants exist for them; used by mapMLoop_atF/mapM_atF and the FueledM instances below) *)
Definition CL_List_mapMLoop_exc_def:
  CL_List_mapMLoop_exc f [] bs = CL_Except_ok (REVERSE bs) /\
  CL_List_mapMLoop_exc f (a :: l) bs =
    CL_Except_bind (f a) (\b. CL_List_mapMLoop_exc f l (b :: bs))
End
Definition CL_List_mapMLoop_FueledM_def:
  CL_List_mapMLoop_FueledM f [] bs = CL_FueledM_pure (REVERSE bs) /\
  CL_List_mapMLoop_FueledM f (a :: l) bs =
    CL_FueledM_bind (f a) (\b. CL_List_mapMLoop_FueledM f l (b :: bs))
End
Definition CL_List_mapM_FueledM_def:
  CL_List_mapM_FueledM f l = CL_List_mapMLoop_FueledM f l []
End

(* Lean: ConLeche.mapMLoop_atF  Verify_BridgeDecl.lean:753 *)
(* No monotonicity side condition on f: the statement is true for any family of functions (data + predicate rule not needed). *)
Theorem CL_mapMLoop_atF:
  !(f:'a -> num -> (CL_CheckError, 'b) CL_Except) (FF:num) (l:'a list) (bs:'b list).
    CL_List_mapMLoop_FueledM f l bs FF = CL_List_mapMLoop_exc (\a. f a FF) l bs
Proof
  gen_tac >> gen_tac >> Induct_on `l` >>
  simp [CL_List_mapMLoop_FueledM_def, CL_List_mapMLoop_exc_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def]
QED

Theorem CL_mapMLoop_exc_append:
  !f l bs. CL_List_mapMLoop_exc f l bs =
    CL_Except_bind (CL_List_mapM_exc f l) (\xs. CL_Except_ok (REVERSE bs ++ xs))
Proof
  gen_tac >> Induct_on `l` >-
    simp [CL_List_mapMLoop_exc_def, CL_List_mapM_exc_def, CL_Except_bind_def] >>
  rpt gen_tac >>
  simp [CL_List_mapMLoop_exc_def, CL_List_mapM_exc_def] >>
  Cases_on `f h` >> simp [CL_Except_bind_def] >>
  Cases_on `CL_List_mapM_exc f l` >> simp [CL_Except_bind_def, APPEND_ASSOC]
QED

(* Lean: ConLeche.mapM_atF  Verify_BridgeDecl.lean:760 *)
(* No monotonicity side condition on f (true without it). *)
Theorem CL_mapM_atF:
  !(f:'a -> num -> (CL_CheckError, 'b) CL_Except) (FF:num) (l:'a list).
    CL_List_mapM_FueledM f l FF = CL_List_mapM_exc (\a. f a FF) l
Proof
  rpt gen_tac >>
  simp [CL_List_mapM_FueledM_def, CL_mapMLoop_atF, CL_mapMLoop_exc_append] >>
  Cases_on `CL_List_mapM_exc (\a. f a FF) l` >> simp [CL_Except_bind_def]
QED

(* Lean: ConLeche.classFormerTys_datF  Verify_BridgeDecl.lean:764 *)
(* CL_FEnv_ok fe: classFormerTy_datF needs it (Lean's FEnv proof fields). *)
Theorem CL_classFormerTys_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(formers:CL_ConstantVal list) (FF:num) (Ms:CL_TargetMajor list).
       CL_List_mapM_FueledM (CL_classFormerTy_FueledM (CL_fueledOpsM mode) fe formers) Ms FF =
         CL_List_mapM_exc (CL_classFormerTy_CheckM (CL_fueledOps mode FF) fe formers) Ms)
Proof
  rpt strip_tac >>
  simp [CL_mapM_atF, CL_classFormerTy_datF] >>
  CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV ETA_CONV))) >> REFL_TAC
QED
