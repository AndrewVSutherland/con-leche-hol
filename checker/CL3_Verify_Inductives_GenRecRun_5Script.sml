Theory CL3_Verify_Inductives_GenRecRun_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT3_Kernel_FEnv CLT_Kernel_Env
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockRec CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.classRecsRulesOk_run  Verify_Inductives_GenRecRun.lean:644 *)
Theorem CL_classRecsRulesOk_run:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (FF:num) (cvGs:CL_ConstantVal list) (cls:num list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
          CL_classRecsRulesOk_CheckM (CL_fueledOps mode FF) feT feR g recOf cvGs cls = CL_Except_ok out ==>
          LENGTH out = MIN (LENGTH cvGs) (LENGTH cls) /\
          (!(i:num) (cvG:CL_ConstantVal) (c:num).
             oEL i cvGs = SOME cvG ==>
             oEL i cls = SOME c ==>
             (?(rhss:CL_Expr list).
                oEL i out = SOME (cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) /\
                CL_classRulesOk_CheckM (CL_fueledOps mode FF) feT feR g recOf cvG c
                  (CL_List_getD g.ctors c []) =
                  CL_Except_ok rhss))))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  map_every qx_gen_tac [‘g’, ‘recOf’, ‘FF’] >> Induct_on ‘cvGs’
  >- simp [Once CL_classRecsRulesOk_CheckM_def, oEL_def, MIN_0] >>
  Cases_on ‘cls’
  >- simp [Once CL_classRecsRulesOk_CheckM_def, oEL_def, MIN_0] >>
  simp [Once CL_classRecsRulesOk_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  gvs []
  >- (simp [MIN_DEF] >> rw []) >>
  Cases_on ‘i’ >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.genRecGen  Verify_Inductives_GenRecRun.lean:681 *)
Definition CL_genRecGen_def:
  (CL_genRecGen : CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_ClassRead -> CL_ClassCtor list list -> CL_Expr list -> CL_ClassGen)
    (p:CL_BlockShape)
    (params:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (formerTysC:CL_Expr list)
    (rd:CL_ClassRead)
    (ctors:CL_ClassCtor list list)
    (pre:CL_Expr list) =
    (<| nP := p.nP ; params := params ; cls := Ms ; formerTys := formerTysC ; slots := rd.slots ; ctors := ctors ; elim := CL_structElimLevel p.elim p.large ; pre := pre |> : CL_ClassGen)
End

(* Lean: ConLeche.GenStageRun  Verify_Inductives_GenRecRun.lean:688 *)
Definition CL_GenStageRun_def:
  CL_GenStageRun (mode:CL_CheckMode) (FF:num) (fe:CL_FEnv) (p:CL_BlockShape) (nestedBit:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms0:CL_TargetMajor list)
    (block:CL_ConstantInfo list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (cvRis:CL_ConstantVal list)
    (Ms:CL_TargetMajor list)
    (ctors:CL_ClassCtor list list)
    (formerTysC:CL_Expr list)
    (pre:CL_Expr list)
    (cvGs:CL_ConstantVal list) <=>
    CL_targetRecPins_CheckM p block = CL_Except_ok () /\
    CL_classStreamRecs_CheckM (CL_fueledOps mode FF) fe p.recs = CL_Except_ok cvRis /\
    0 < CL_BlockShape_k p /\
    ~(p.large /\
      ~CL_blockLargeElimAllowed p (nestedBit \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms0)) /\
    CL_classesNfs_CheckM (CL_fueledOps mode FF) fe.env p
      (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p))
      tbl
      Ms0 =
      CL_Except_ok Ms /\
    CL_classesCtors_CheckM (CL_fueledOps mode FF) fe.env p
      (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p))
      rd
      Ms
      0
      Ms =
      CL_Except_ok ctors /\
    LENGTH (FILTER CL_ClassSlot_isMinor rd.slots) = SUM (MAP (\x. LENGTH x) ctors) /\
    CL_List_mapM_exc (CL_classFormerTy_CheckM (CL_fueledOps mode FF) fe (CL_BlockShape_formers p)) Ms =
      CL_Except_ok formerTysC /\
    CL_ClassGen_prefixBinders (CL_genRecGen p params Ms formerTysC rd ctors []) = SOME pre /\
    CL_classRecTysOk_CheckM (CL_fueledOps mode FF) fe (CL_genRecGen p params Ms formerTysC rd ctors pre)
      (CL_BlockShape_k p)
      p.recs
      cvRis
      rd.recCls =
      CL_Except_ok cvGs /\
    CL_classRecsRulesOk_CheckM (CL_fueledOps mode FF) fe (CL_classFeR p Ms cvGs rd.recCls fe)
      (CL_genRecGen p params Ms formerTysC rd ctors pre)
      (CL_classRecOf rd.recCls cvGs)
      cvGs
      rd.recCls =
      CL_Except_ok out
End
