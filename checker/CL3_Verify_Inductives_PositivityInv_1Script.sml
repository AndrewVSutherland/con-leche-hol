Theory CL3_Verify_Inductives_PositivityInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockInstall CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_InstLevels_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.nestCtors_typed  Verify_Inductives_PositivityInv.lean:27 *)
Theorem CL_nestCtors_typed:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cs:(CL_ConstantVal # num) list) (st:CL_NestState) (os:(CL_NestFieldKind list # CL_Expr) list) (st':CL_NestState).
    CL_nestCtors_CheckM ctx ops env rec prog hi us ds names holes cs st = CL_Except_ok (os, st') ==>
    LENGTH os = LENGTH cs /\
    (!(j:num) (ctor:CL_ConstantVal # num).
       oEL j cs = SOME ctor ==>
       (?(crest:CL_Expr) (ty:CL_Expr) (u:CL_Level).
          CL_nestCrest names us ds holes
            (CL_Expr_instantiateLevelParams (FST ctor).levelParams us (FST ctor).type) =
            SOME crest /\
          ops.inferType env hi crest = CL_Except_ok ty /\
          ops.ensureSort env hi ty = CL_Except_ok u))
Proof
  ntac 10 gen_tac >> Induct_on ‘cs’
  >- simp [CL_nestCtors_CheckM_def, oEL_def] >>
  gen_tac >> PairCases_on ‘h’ >>
  simp [CL_nestCtors_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok,
        EXISTS_PROD, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> gvs [] >>
  qpat_x_assum ‘!st os st'. _’ (drule_then strip_assume_tac) >>
  simp [] >> rpt gen_tac >> Cases_on ‘j’ >> simp [oEL_def]
  >- (strip_tac >> gvs [] >> drule CL_unwrapOr_ok >> metis_tac []) >>
  metis_tac []
QED

(* Lean: ConLeche.nestRoot_inv  Verify_Inductives_PositivityInv.lean:83 *)
Theorem CL_nestRoot_inv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (holes:CL_Expr list) (css:(CL_ConstantVal # num) list list) (st:CL_NestState) (outs:(CL_NestFieldKind list # CL_Expr) list list) (st':CL_NestState).
    CL_nestRoot_CheckM ops env ctx holes css st = CL_Except_ok (outs, st') ==>
    LENGTH outs = LENGTH css /\
    (!(c:num) (cs:(CL_ConstantVal # num) list).
       oEL c css = SOME cs ==>
       (?(st0:CL_NestState) (os:(CL_NestFieldKind list # CL_Expr) list) (st1:CL_NestState).
          CL_nestCtors_CheckM ctx ops env
            (\(crest:CL_Expr). CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel crest))
            []
            (CL_NestCtx_hiAt ctx 0)
            (MAP CL_Level_param ctx.lps)
            ctx.params
            ctx.names
            holes
            cs
            st0 =
            CL_Except_ok (os, st1) /\
          oEL c outs = SOME os))
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >>
  Induct_on ‘css’
  >- simp [CL_nestRoot_CheckM_def, oEL_def] >>
  simp [CL_nestRoot_CheckM_def, CL_Except_bind_ok, EXISTS_PROD] >>
  rpt gen_tac >> strip_tac >> gvs [] >>
  conj_tac
  >- metis_tac [] >>
  rpt gen_tac >> Cases_on ‘c’ >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.checkAbsCtorSorts_inv  Verify_Inductives_PositivityInv.lean:123 *)
Theorem CL_checkAbsCtorSorts_inv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (cs:(CL_ConstantVal # num) list) (os:(CL_NestFieldKind list # CL_Expr) list).
    CL_checkAbsCtorSorts_CheckM ops env ctx cs os = CL_Except_ok () ==>
    (!(j:num) (ctor:CL_ConstantVal # num) (oo:CL_NestFieldKind list # CL_Expr).
       oEL j cs = SOME ctor ==>
       oEL j os = SOME oo ==>
       CL_Expr_allLevelParamsDefined ctx.lps (SND oo) /\
       (?(xq:CL_Expr list # CL_Expr).
          CL_openPisAtFvars (SND ctor) (SND oo) (CL_NestCtx_hiAt ctx 0) = SOME xq /\
          CL_checkStructFieldSortsI_CheckM ops env (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T) F
            ctx.sort
            (CL_NestCtx_hiAt ctx 0)
            (FST xq)
            []
            (SND ctor) =
            CL_Except_ok ()))
Proof
  gen_tac >> gen_tac >> gen_tac >> Induct_on ‘cs’ >>
  simp [oEL_def] >> ntac 2 gen_tac >> Cases_on ‘os’ >> simp [oEL_def] >>
  simp [CL_checkAbsCtorSorts_CheckM_def, CL_Except_bind_simps, AllCaseEqs(),
        CL_Except_bind_ok] >>
  rpt strip_tac >> Cases_on ‘j’ >> gvs [oEL_def] >>
  metis_tac [CL_unwrapOr_ok]
QED

(* Lean: ConLeche.checkAbsCtorSortsAll_inv  Verify_Inductives_PositivityInv.lean:157 *)
Theorem CL_checkAbsCtorSortsAll_inv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (css:(CL_ConstantVal # num) list list) (oss:(CL_NestFieldKind list # CL_Expr) list list).
    CL_checkAbsCtorSortsAll_CheckM ops env ctx css oss = CL_Except_ok () ==>
    (!(c:num) (cs:(CL_ConstantVal # num) list) (os:(CL_NestFieldKind list # CL_Expr) list).
       oEL c css = SOME cs ==>
       oEL c oss = SOME os ==>
       CL_checkAbsCtorSorts_CheckM ops env ctx cs os = CL_Except_ok ())
Proof
  gen_tac >> gen_tac >> gen_tac >> Induct_on ‘css’ >>
  simp [oEL_def] >> ntac 2 gen_tac >> Cases_on ‘oss’ >>
  simp [oEL_def, CL_checkAbsCtorSortsAll_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> Cases_on ‘c’ >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.blockNestCtx_inv  Verify_Inductives_PositivityInv.lean:178 *)
Theorem CL_blockNestCtx_inv:
  !(p:CL_BlockShape) (findQ:CL_Name -> CL_ConstantInfo option) (ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_blockNestCtx_CheckM p findQ = CL_Except_ok (ctx, holes) ==>
    (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
       ctx = CL_BlockShape_nestCtx p fvsP findQ /\
       CL_nestHoles ctx = SOME holes)
Proof
  simp [CL_blockNestCtx_CheckM_def, CL_Except_bind_ok, EXISTS_PROD] >>
  rpt strip_tac >> gvs [] >> metis_tac [CL_unwrapOr_ok]
QED

(* Lean: ConLeche.PositivityRun  Verify_Inductives_PositivityInv.lean:202 *)
Definition CL_PositivityRun_def:
  (CL_PositivityRun : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> CL_BlockShape -> CL_NestFieldKind list list list -> CL_Expr list list -> CL_NestState -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env1:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (p:CL_BlockShape)
    (kinds:CL_NestFieldKind list list list)
    (nfs:CL_Expr list list)
    (pos:CL_NestState) <=>
    ?(outs:(CL_NestFieldKind list # CL_Expr) list list).
      CL_checkBlockPositivity_CheckM ops env1 findQ p = CL_Except_ok (outs, pos) /\
      kinds = CL_nestOutKinds outs /\
      nfs =
        MAP
          (\(x:(CL_NestFieldKind list # CL_Expr) list).
             MAP (\(x1:CL_NestFieldKind list # CL_Expr). SND x1) x)
          outs
End

(* Lean: ConLeche.checkBlockPositivity_inv  Verify_Inductives_PositivityInv.lean:210 *)
Theorem CL_checkBlockPositivity_inv:
  !(ops:CL_CheckerOps_CheckM) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
    CL_PositivityRun ops env1 findQ p kinds nfs pos ==>
    (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list) (outs:(CL_NestFieldKind list # CL_Expr) list list).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
       CL_nestHoles (CL_BlockShape_nestCtx p fvsP findQ) = SOME holes /\
       CL_nestUniform_CheckM (CL_BlockShape_nestCtx p fvsP findQ) (CL_BlockShape_memberCtors p) =
         CL_Except_ok () /\
       CL_nestRoot_CheckM ops env1 (CL_BlockShape_nestCtx p fvsP findQ) holes (CL_BlockShape_memberCtors p)
         <| keys := [] ; active := [] ; ctorNfs := [] |> =
         CL_Except_ok (outs, pos) /\
       CL_checkAbsCtorSortsAll_CheckM ops env1 (CL_BlockShape_nestCtx p fvsP findQ)
         (CL_BlockShape_memberCtors p)
         outs =
         CL_Except_ok () /\
       kinds =
         MAP
           (\(x:(CL_NestFieldKind list # CL_Expr) list).
              MAP (\(x1:CL_NestFieldKind list # CL_Expr). FST x1) x)
           outs /\
       nfs =
         MAP
           (\(x:(CL_NestFieldKind list # CL_Expr) list).
              MAP (\(x1:CL_NestFieldKind list # CL_Expr). SND x1) x)
           outs)
Proof
  simp [CL_PositivityRun_def, CL_checkBlockPositivity_CheckM_def,
        CL_Except_bind_ok, EXISTS_PROD, CL_nestOutKinds_def] >>
  rpt strip_tac >> gvs [] >>
  drule CL_blockNestCtx_inv >> strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.rootCrest_eq  Verify_Inductives_PositivityInv.lean:250 *)
Theorem CL_rootCrest_eq:
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (cv:CL_ConstantVal).
    cv.levelParams = ctx.lps ==>
    CL_nestCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.params holes
      (CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param ctx.lps) cv.type) =
      CL_nestCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.params holes cv.type
Proof
  simp [CL_Expr_instantiateLevelParams_self]
QED
