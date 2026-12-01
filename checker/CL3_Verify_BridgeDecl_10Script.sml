Theory CL3_Verify_BridgeDecl_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_BlockRec
  CL3_Kernel_CheckDecl_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.genRecCheck (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_genRecCheck_CheckM_def:
  (CL_genRecCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> num -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (block:CL_ConstantInfo list) =
    CL_FueledM_bind (CL_targetRecPins_FueledM p block) (\(xr:unit).
    CL_FueledM_bind (CL_classStreamRecs_FueledM ops fe p.recs) (\(cvRis:CL_ConstantVal list).
    let xdo_jp = (\(xr1:unit).
             let xdo_jp = (\(xr2:unit).
                      let formerTys = MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p) in
                      CL_FueledM_bind (CL_classesNfs_FueledM ops fe.env p formerTys tbl Ms) (\(Ms1:CL_TargetMajor list).
                      CL_FueledM_bind (CL_classesCtors_FueledM ops fe.env p formerTys rd Ms1 0 Ms1) (\(ctors:CL_ClassCtor list list).
                      let xdo_jp = (\(xr3:unit).
                               CL_FueledM_bind (CL_List_mapM_FueledM (CL_classFormerTy_FueledM ops fe (CL_BlockShape_formers p))
                                    Ms1) (\(formerTysC:CL_Expr list).
                               let elim = CL_structElimLevel p.elim p.large in
                               let g0 = (<| nP := p.nP ; params := params ; cls := Ms1 ; formerTys := formerTysC ; slots := rd.slots ; ctors := ctors ; elim := elim ; pre := [] |> : CL_ClassGen) in
                               CL_FueledM_bind (CL_unwrapOr_FueledM (CL_ClassGen_prefixBinders g0)
                                    (CL_CheckError_internal (CL_Str "generated recursor: recursor prefix"))) (\(pre:CL_Expr list).
                               let g = (<| nP := g0.nP ; params := g0.params ; cls := g0.cls ; formerTys := g0.formerTys ; slots := g0.slots ; ctors := g0.ctors ; elim := g0.elim ; pre := pre |> : CL_ClassGen) in
                               CL_FueledM_bind (CL_classRecTysOk_FueledM ops fe g (CL_BlockShape_k p) p.recs cvRis rd.recCls) (\(cvGs:CL_ConstantVal list).
                               CL_classRecsRulesOk_FueledM ops fe (CL_classFeR p Ms1 cvGs rd.recCls fe) g
                                 (CL_classRecOf rd.recCls cvGs)
                                 cvGs
                                 rd.recCls)))) in
                      if LENGTH (FILTER CL_ClassSlot_isMinor rd.slots) = SUM (MAP (\x. LENGTH x) ctors) then
                        xdo_jp ()
                      else
                        CL_FueledM_bind (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))) (\(xr3:unit).
                        xdo_jp xr3)))) in
             if p.large /\
                ~CL_blockLargeElimAllowed p (nestedBit \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms) then
               CL_FueledM_bind (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))) (\(xr2:unit).
               xdo_jp xr2)
             else
               xdo_jp ()) in
    if 0 < CL_BlockShape_k p then
      xdo_jp ()
    else
      CL_FueledM_bind (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "generated recursor: the block declares no family"))) (\(xr1:unit).
      xdo_jp xr1)))
End

Theorem bridge10_consBlockRecsBareF_ok[local]:
  !xs p n fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p n xs fe)
Proof
  Induct_on `xs` >- simp [CL_consBlockRecsBareF_def] >>
  rpt gen_tac >> strip_tac >>
  qmatch_goalsub_rename_tac `CL_consBlockRecsBareF _ _ (hd::tl) _` >>
  PairCases_on `hd` >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

Theorem bridge10_classFeR_ok[local]:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvs cls fe)
Proof
  simp [CL_classFeR_def, bridge10_consBlockRecsBareF_ok]
QED

(* Lean: ConLeche.genRecCheck_datF  Verify_BridgeDecl.lean:864 *)
(* CL_FEnv_ok fe: classFormerTy_datF etc. need it. *)
Theorem CL_genRecCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (block:CL_ConstantInfo list) (FF:num).
       CL_genRecCheck_FueledM (CL_fueledOpsM mode) fe p nestedBit params tbl rd Ms block FF =
         CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms block)
Proof
  rpt strip_tac >>
  simp [CL_genRecCheck_CheckM_def,
        CL3_Kernel_Inductives_GenRec_1Theory.CL_genRecCheck_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_Except_bind_simps, CL_unwrapOr_atF, CL_targetRecPins_datF,
        CL_classStreamRecs_datF, CL_classesNfs_datF, CL_classesCtors_datF,
        CL_classFormerTys_datF, CL_classRecTysOk_datF,
        CL_classRecsRulesOk_datF, bridge10_classFeR_ok]
QED

(* Aux: FueledM instance of ConLeche.checkBlockRec (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkBlockRec_CheckM_def:
  (CL_checkBlockRec_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> num -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (nested:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (block:CL_ConstantInfo list) =
    CL_genRecCheck_FueledM ops (CL_mkFEnv env) p nested params tbl rd Ms block
End

(* Lean: ConLeche.checkBlockRec_datF  Verify_BridgeDecl.lean:878 *)
Theorem CL_checkBlockRec_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (block:CL_ConstantInfo list) (FF:num).
    CL_checkBlockRec_FueledM (CL_fueledOpsM mode) env p nested params tbl rd Ms block FF =
      CL_checkBlockRec_CheckM (CL_fueledOps mode FF) env p nested params tbl rd Ms block
Proof
  simp [CL_checkBlockRec_CheckM_def,
        CL3_Kernel_Inductives_BlockTail_1Theory.CL_checkBlockRec_CheckM_def,
        CL_genRecCheck_datF, CL_FEnv_ok_mkFEnv]
QED
