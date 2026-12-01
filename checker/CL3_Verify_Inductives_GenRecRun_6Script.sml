Theory CL3_Verify_Inductives_GenRecRun_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts
  CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_BlockRec CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_ClassRead_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.GenStageRun.g  Verify_Inductives_GenRecRun.lean:728 *)
Definition CL_GenStageRun_g_def:
  (CL_GenStageRun_g : CL_CheckMode -> num -> CL_FEnv -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list -> CL_ClassGen)
    (mode:CL_CheckMode)
    (FF:num)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms0:CL_TargetMajor list)
    (block:CL_ConstantInfo list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (R:CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list) =
    CL_genRecGen p params (FST (SND R)) (FST (SND (SND (SND R)))) rd (FST (SND (SND R)))
      (FST (SND (SND (SND (SND R)))))
End

(* Lean: ConLeche.genRecCheck_run  Verify_Inductives_GenRecRun.lean:735 *)
Theorem CL_genRecCheck_run:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       (?(x:CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenStageRun mode FF fe p nestedBit params tbl rd Ms0 block out (FST x) (FST (SND x))
            (FST (SND (SND x)))
            (FST (SND (SND (SND x))))
            (FST (SND (SND (SND (SND x)))))
            (SND (SND (SND (SND (SND x))))) /\
          T))
Proof
  rpt strip_tac
  >> qpat_x_assum ‘CL_genRecCheck_CheckM _ _ _ _ _ _ _ _ _ = _’ mp_tac
  >> simp [CL_genRecCheck_CheckM_def, LET_THM, Once CL_Except_bind_ok]
  >> strip_tac
  >> qpat_x_assum ‘CL_Except_bind _ _ = _’ mp_tac
  >> simp [Once CL_Except_bind_ok]
  >> strip_tac
  >> ntac 2 (qpat_x_assum ‘(if _ then _ else _) = _’ mp_tac
             >> IF_CASES_TAC >> simp [CL_Except_bind_simps] >> strip_tac)
  >> ntac 2 (qpat_x_assum ‘CL_Except_bind _ _ = _’ mp_tac
             >> simp [Once CL_Except_bind_ok] >> strip_tac)
  >> qpat_x_assum ‘(if _ then _ else _) = _’ mp_tac
  >> IF_CASES_TAC >> simp [CL_Except_bind_simps] >> strip_tac
  >> ntac 3 (qpat_x_assum ‘CL_Except_bind _ _ = _’ mp_tac
             >> simp [Once CL_Except_bind_ok] >> strip_tac)
  >> rename1 ‘CL_classStreamRecs_CheckM _ _ _ = CL_Except_ok cvRis’
  >> rename1 ‘CL_classesNfs_CheckM _ _ _ _ _ _ = CL_Except_ok Ms’
  >> rename1 ‘CL_List_mapM_exc _ _ = CL_Except_ok formerTysC’
  >> rename1 ‘CL_unwrapOr_CheckM _ _ = CL_Except_ok pre’
  >> rename1 ‘CL_classRecTysOk_CheckM _ _ _ _ _ _ _ = CL_Except_ok cvGs’
  >> drule (prove (``!x e a. CL_unwrapOr_CheckM x e = CL_Except_ok a ==> x = SOME a``,
                   Cases_on ‘x’ >> simp [CL_unwrapOr_CheckM_def]))
  >> strip_tac
  >> qexists_tac ‘(cvRis,Ms,ctors,formerTysC,pre,cvGs)’
  >> gvs [CL_GenStageRun_def, CL_genRecGen_def]
QED

(* Lean: ConLeche.GenRecRun  Verify_Inductives_GenRecRun.lean:770 *)
Definition CL_GenRecRun_def:
  CL_GenRecRun (mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape)
    (nb:bool)
    (pos:CL_NestState)
    (block:CL_ConstantInfo list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (cvRis:CL_ConstantVal list)
    (rd:CL_ClassRead)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    (keys:CL_ClassKey list)
    (Ms0:CL_TargetMajor list)
    (st:CL_NestState)
    (Ms:CL_TargetMajor list)
    (ctors:CL_ClassCtor list list)
    (formerTysC:CL_Expr list)
    (pre:CL_Expr list)
    (cvGs:CL_ConstantVal list) <=>
    CL_targetRecPins_CheckM p block = CL_Except_ok () /\
    CL_classStreamRecs_CheckM (CL_fueledOps mode FF) fe p.recs = CL_Except_ok cvRis /\
    CL_classRead p.nP (CL_classNPcOf p fe1) p.recs = SOME rd /\
    CL_blockNestCtx_CheckM p (CL_FEnv_findQ fe1) = CL_Except_ok (ctx, holes) /\
    CL_List_mapM_exc (CL_classKeyOf_CheckM p.nP ctx.params) (CL_ClassRead_classes rd) = CL_Except_ok keys /\
    CL_classMajors_CheckM (CL_fueledOps mode FF) fe1 p ctx.params keys = CL_Except_ok Ms0 /\
    (!(i:num) (key:CL_ClassKey).
       oEL i keys = SOME key ==>
       (?(M:CL_TargetMajor). oEL i Ms0 = SOME M /\ (?(x:unit). CL_ClassMajorRun mode FF fe p ctx.params key M x /\ T))) /\
    (!(t:num). t < CL_BlockShape_k p ==> LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms0) = 1) /\
    0 < CL_BlockShape_k p /\
    ~(p.large /\
      ~CL_blockLargeElimAllowed p (nb \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms0)) /\
    CL_nestSeeds_CheckM (CL_fueledOps mode FF) env1 ctx (CL_classSeeds ctx holes Ms0) pos = CL_Except_ok st /\
    CL_classesNfs_CheckM (CL_fueledOps mode FF) fe.env p
      (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p))
      st.ctorNfs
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
    CL_ClassGen_prefixBinders (CL_genRecGen p ctx.params Ms formerTysC rd ctors []) = SOME pre /\
    CL_classRecTysOk_CheckM (CL_fueledOps mode FF) fe (CL_genRecGen p ctx.params Ms formerTysC rd ctors pre)
      (CL_BlockShape_k p)
      p.recs
      cvRis
      rd.recCls =
      CL_Except_ok cvGs /\
    CL_classRecsRulesOk_CheckM (CL_fueledOps mode FF) fe (CL_classFeR p Ms cvGs rd.recCls fe)
      (CL_genRecGen p ctx.params Ms formerTysC rd ctors pre)
      (CL_classRecOf rd.recCls cvGs)
      cvGs
      rd.recCls =
      CL_Except_ok out
End

(* Lean: ConLeche.GenRecRun.g  Verify_Inductives_GenRecRun.lean:833 *)
Definition CL_GenRecRun_g_def:
  (CL_GenRecRun_g : CL_CheckMode -> num -> CL_FEnv -> CL_Env -> CL_FEnv -> CL_BlockShape -> bool -> CL_NestState -> CL_ConstantInfo list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list -> CL_ClassGen)
    (mode:CL_CheckMode)
    (FF:num)
    (fe1:CL_FEnv)
    (env1:CL_Env)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
    (pos:CL_NestState)
    (block:CL_ConstantInfo list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list) =
    CL_genRecGen p (FST (SND (SND R))).params (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
      (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
      (FST (SND R))
      (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
      (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
End

(* Lean: ConLeche.genRecRun_of  Verify_Inductives_GenRecRun.lean:840 *)
Theorem CL_genRecRun_of:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_FEnv_ok fe1 ==>
    CL_FEnv_ok fe ==>
    CL_ClassEnvAgree (CL_fueledOps mode FF) p fe1 fe ==>
    (!(ctx:CL_NestCtx) (holes:CL_Expr list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (st:CL_NestState).
       CL_blockNestCtx_CheckM p (CL_FEnv_findQ fe1) = CL_Except_ok (ctx, holes) ==>
       CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) fe1 p ctx.params = CL_Except_ok (rd, Ms0) ==>
       CL_nestSeeds_CheckM (CL_fueledOps mode FF) env1 ctx (CL_classSeeds ctx holes Ms0) pos = CL_Except_ok st ==>
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nb ctx.params st.ctorNfs rd Ms0 block = CL_Except_ok out ==>
       (?R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list. CL_GenRecRun mode FF fe1 env1 fe p nb pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))))
Proof
  rpt strip_tac
  >> ‘?keys. CL_ClassesRun mode FF fe1 p ctx.params rd Ms0 keys’ by
    metis_tac [CL_checkBlockClasses_run]
  >> ‘?x. CL_GenStageRun mode FF fe p nb ctx.params st.ctorNfs rd Ms0 block out
       (FST x) (FST (SND x)) (FST (SND (SND x))) (FST (SND (SND (SND x))))
       (FST (SND (SND (SND (SND x))))) (SND (SND (SND (SND (SND x)))))’ by
    metis_tac [CL_genRecCheck_run]
  >> PairCases_on ‘x’
  >> fs [CL_ClassesRun_def, CL_GenStageRun_def]
  >> qexists_tac ‘(x0,rd,ctx,holes,keys,Ms0,st,x1,x2,x3,x4,x5)’
  >> simp [CL_GenRecRun_def]
  >> rpt strip_tac
  >> ‘?M. oEL i Ms0 = SOME M /\ (?u:unit. CL_ClassMajorRun mode FF fe1 p ctx.params key M u)’ by
       (simp [CL_ClassMajorRun_def] >>
        metis_tac [SIMP_RULE bool_ss [CL_ClassMajorRun_def] CL_classMajors_run])
  >> qexists_tac ‘M’
  >> gvs [CL_ClassMajorRun_def]
  >> metis_tac [SIMP_RULE bool_ss [CL_ClassMajorRun_def] CL_ClassMajorRun_transport]
QED

(* Lean: ConLeche.GenRecRun.majors  Verify_Inductives_GenRecRun.lean:871 *)
Theorem CL_GenRecRun_majors:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_FEnv_ok fe1 ==>
    CL_GenRecRun mode FF fe1 env1 fe p nb pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    LENGTH (FST (SND (SND (SND (SND (SND R)))))) = LENGTH (FST (SND (SND (SND (SND R))))) /\
    (!(i:num) (key:CL_ClassKey).
       oEL i (FST (SND (SND (SND (SND R))))) = SOME key ==>
       (?(M:CL_TargetMajor). oEL i (FST (SND (SND (SND (SND (SND R)))))) = SOME M /\
          (?x. CL_ClassMajorRun mode FF fe p (FST (SND (SND R))).params key M x /\ T)))
Proof
  rw [CL_GenRecRun_def]
  >> (metis_tac [CL_classMajors_run] ORELSE
      (fs [CL_ClassMajorRun_def] >> metis_tac []))
QED

(* Lean: ConLeche.GenRecRun.keys_length  Verify_Inductives_GenRecRun.lean:881 *)
Theorem CL_GenRecRun_keys_length:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF fe1 env1 fe p nb pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    LENGTH (FST (SND (SND (SND (SND R))))) = LENGTH (CL_ClassRead_classes (FST (SND R)))
Proof
  rw [CL_GenRecRun_def]
  >> qpat_x_assum ‘CL_List_mapM_exc (CL_classKeyOf_CheckM _ _) _ = _’
       (mp_tac o MATCH_MP CL_mapM_ok_length)
  >> simp []
QED
