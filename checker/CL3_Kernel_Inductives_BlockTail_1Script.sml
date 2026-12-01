Theory CL3_Kernel_Inductives_BlockTail_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_CoreDefs CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs
  CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_Kernel_Name CL_Kernel_Name_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkBlockPass  Kernel_Inductives_BlockTail.lean:44 *)
Definition CL_checkBlockPass_CheckM_def:
  (CL_checkBlockPass_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> bool -> (CL_CheckError, CL_Env CL_BlockPass) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p0:CL_BlockShape)
    (isRec:bool) =
    CL_Except_bind (CL_checkBlockInds_CheckM ops env p0 isRec) (\(xx:CL_Env # CL_BlockShape).
    let ((env1:CL_Env), (p1:CL_BlockShape)) = xx in
    CL_Except_bind (CL_checkBlockCtors_CheckM ops env1 env1 p1 p1.members) (\(xr:unit).
    CL_Except_bind (CL_blockNestCtx_CheckM p1 (CL_Env_findQ env1)) (\(xx1:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), (holes:CL_Expr list)) = xx1 in
    CL_Except_bind (CL_checkBlockClasses_CheckM ops (CL_mkFEnv env1) p1 ctx.params) (\(xx2:CL_ClassRead # CL_TargetMajor list).
    let ((rd:CL_ClassRead), (Ms:CL_TargetMajor list)) = xx2 in
    CL_Except_bind (CL_checkBlockPositivity_CheckM ops env1 (CL_Env_findQ env1) p1) (\(xx3:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((outs:(CL_NestFieldKind list # CL_Expr) list list), (pos:CL_NestState)) = xx3 in
    CL_Except_bind (CL_nestSeeds_CheckM ops env1 ctx (CL_classSeeds ctx holes Ms) pos) (\(st:CL_NestState).
    CL_Except_ok
      <| env1 := env1 ;
         p := p1 ;
         kinds := CL_nestOutKinds outs ;
         params := ctx.params ;
         rd := rd ;
         cls := Ms ;
         tbl := st.ctorNfs |>))))))
End

(* Lean: ConLeche.checkBlockRec  Kernel_Inductives_BlockTail.lean:64 *)
Definition CL_checkBlockRec_CheckM_def:
  (CL_checkBlockRec_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (nested:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (block:CL_ConstantInfo list) =
    CL_genRecCheck_CheckM ops (CL_mkFEnv env) p nested params tbl rd Ms block
End

(* Lean: ConLeche.consBlockRecsT  Kernel_Inductives_BlockTail.lean:79 *)
Definition CL_consBlockRecsT_def:
  (CL_consBlockRecsT : CL_BlockShape -> num -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    _
    []
    (env:CL_Env) =
    env /\
  (CL_consBlockRecsT : CL_BlockShape -> num -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    (m:num)
    (((cv:CL_ConstantVal), ((M:CL_TargetMajor), (rhss:CL_Expr list))) ::
       (rest:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list))
    (env:CL_Env) =
    CL_consBlockRecsT p (m + 1) rest
      <| consts := (CL_ConstantInfo_recInfo cv (CL_BlockShape_majorIdxAt p m) (CL_BlockShape_rulePrefixAt p m)
                    (CL_recKExpected p M)
                    (CL_generatedRules (CL_BlockShape_rulePrefixAt p m) M rhss) ::
                    env.consts) ;
         tables := env.tables |>
End

(* Lean: ConLeche.checkBlockTables  Kernel_Inductives_BlockTail.lean:92 *)
Definition CL_checkBlockTables_CheckM_def:
  (CL_checkBlockTables_CheckM : CL_Env -> CL_ProjTable list -> (CL_CheckError, unit) CL_Except) (env:CL_Env)
    [] =
    CL_Except_ok () /\
  (CL_checkBlockTables_CheckM : CL_Env -> CL_ProjTable list -> (CL_CheckError, unit) CL_Except) (env:CL_Env)
    ((t:CL_ProjTable) :: (rest:CL_ProjTable list)) =
    CL_Except_bind (CL_checkStructProjTable_CheckM t env) (\(xr:unit). CL_checkBlockTables_CheckM env rest)
End

Definition CL_checkBlockTables_CheckCM_def:
  (CL_checkBlockTables_CheckCM : CL_Env -> CL_ProjTable list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (env:CL_Env)
    [] =
    CL_StateT_pure () /\
  (CL_checkBlockTables_CheckCM : CL_Env -> CL_ProjTable list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (env:CL_Env)
    ((t:CL_ProjTable) :: (rest:CL_ProjTable list)) =
    CL_StateT_bind (CL_checkStructProjTable_CheckCM t env) (\(xr:unit).
    CL_checkBlockTables_CheckCM env rest)
End

Definition CL_checkBlockTables_FueledM_def:
  (CL_checkBlockTables_FueledM : CL_Env -> CL_ProjTable list -> num -> (CL_CheckError, unit) CL_Except)
    (env:CL_Env)
    [] =
    CL_FueledM_pure () /\
  (CL_checkBlockTables_FueledM : CL_Env -> CL_ProjTable list -> num -> (CL_CheckError, unit) CL_Except)
    (env:CL_Env)
    ((t:CL_ProjTable) :: (rest:CL_ProjTable list)) =
    CL_FueledM_bind (CL_checkStructProjTable_FueledM t env)
      (\(xr:unit). CL_checkBlockTables_FueledM env rest)
End

(* Lean: ConLeche.checkBlockTail  Kernel_Inductives_BlockTail.lean:100 *)
Definition CL_checkBlockTail_CheckM_def:
  (CL_checkBlockTail_CheckM : CL_CheckerOps_CheckM -> CL_ConstantInfo list -> CL_Env CL_BlockPass -> CL_ProjTable list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (block:CL_ConstantInfo list)
    (q:CL_Env CL_BlockPass)
    (Q:CL_ProjTable list) =
    let p = q.p in
    CL_Except_bind (CL_checkBlockIdxSorts_CheckM ops q.env1 p p.members) (\(xr:unit).
    let env2 = CL_consBlockCtors p.nP (CL_BlockShape_ctorGroups p) q.env1 in
    CL_Except_bind (CL_checkBlockRec_CheckM ops env2 p (CL_blockNestedBit p q.kinds) q.params q.tbl q.rd q.cls block) (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_Except_bind (CL_streamKCheck_CheckM p p.recs out) (\(xr1:unit).
    CL_Except_bind (CL_streamRecsCheck_CheckM ops (CL_mkFEnv (CL_consBlockRecsT p 0 out env2)) p.recs out) (\(xr2:unit).
    CL_checkBlockTables_CheckM env2 Q))))
End

(* Lean: ConLeche.reduceMember  Kernel_Inductives_BlockTail.lean:124 *)
Definition CL_reduceMember_CheckM_def:
  (CL_reduceMember_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_MemberShape -> num -> (CL_CheckError, CL_MemberShape) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ms:CL_MemberShape)
    (nP:num) =
    if CL_formerDefHeaded ms.cvT then
      if MEM ms.cvT.name CL_declinedAtDefinition then
        CL_Except_error
          (CL_CheckError_notImplemented
             (I (CL_Str "this family stored at a definition (") ++ CL_Name_render ms.cvT.name ++
                I (CL_Str ")")))
      else
        CL_Except_bind (CL_checkConstantVal_CheckM ops env ms.cvT F F F) (\(xr:unit).
        CL_Except_bind (CL_reducedFormer_CheckM ops env ms.cvT (nP + ms.nIdx)) (\(cvR:CL_ConstantVal).
        CL_Except_bind (ops.isDefEq env 0 ms.cvT.type cvR.type) (\(r:bool).
        let xdo_jp = (\(xr1:unit).
                 CL_Except_ok
                   (<| cvT := cvR ; declared := ms.declared ; nIdx := ms.nIdx ; ctors := ms.ctors |> : CL_MemberShape)) in
        if r then
          xdo_jp ()
        else
          CL_Except_bind (CL_Except_error
               (CL_CheckError_invalid
                  (CL_Str "direct sum: a type former's declared type and its reduct differ"))) (\(xr1:unit).
          xdo_jp xr1))))
    else
      CL_Except_ok ms
End

Definition CL_reduceMember_CheckCM_def:
  (CL_reduceMember_CheckCM : CL_CheckerOps -> CL_Env -> CL_MemberShape -> num -> CL_Cached_CState -> (CL_CheckError, CL_MemberShape # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ms:CL_MemberShape)
    (nP:num) =
    if CL_formerDefHeaded ms.cvT then
      if MEM ms.cvT.name CL_declinedAtDefinition then
        CL_StateT_throw
          (CL_CheckError_notImplemented
             (I (CL_Str "this family stored at a definition (") ++ CL_Name_render ms.cvT.name ++
                I (CL_Str ")")))
      else
        CL_StateT_bind (CL_checkConstantVal_CheckCM ops env ms.cvT F F F) (\(xr:unit).
        CL_StateT_bind (CL_reducedFormer_CheckCM ops env ms.cvT (nP + ms.nIdx)) (\(cvR:CL_ConstantVal).
        CL_StateT_bind (ops.isDefEq env 0 ms.cvT.type cvR.type) (\(r:bool).
        let xdo_jp = (\(xr1:unit).
                 CL_StateT_pure
                   (<| cvT := cvR ; declared := ms.declared ; nIdx := ms.nIdx ; ctors := ms.ctors |> : CL_MemberShape)) in
        if r then
          xdo_jp ()
        else
          CL_StateT_bind (CL_StateT_throw
               (CL_CheckError_invalid
                  (CL_Str "direct sum: a type former's declared type and its reduct differ"))) (\(xr1:unit).
          xdo_jp xr1))))
    else
      CL_StateT_pure ms
End

Definition CL_reduceMember_FueledM_def:
  (CL_reduceMember_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_MemberShape -> num -> num -> (CL_CheckError, CL_MemberShape) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ms:CL_MemberShape)
    (nP:num) =
    if CL_formerDefHeaded ms.cvT then
      if MEM ms.cvT.name CL_declinedAtDefinition then
        CL_FueledM_throw
          (CL_CheckError_notImplemented
             (I (CL_Str "this family stored at a definition (") ++ CL_Name_render ms.cvT.name ++
                I (CL_Str ")")))
      else
        CL_FueledM_bind (CL_checkConstantVal_FueledM ops env ms.cvT F F F)
          (\(xr:unit).
             CL_FueledM_bind (CL_reducedFormer_FueledM ops env ms.cvT (nP + ms.nIdx))
               (\(cvR:CL_ConstantVal).
                  CL_FueledM_bind (ops.isDefEq env 0 ms.cvT.type cvR.type)
                    (\(r:bool).
                       let xdo_jp = (\(xr1:unit).
                                CL_FueledM_pure
                                  (<| cvT := cvR ; declared := ms.declared ; nIdx := ms.nIdx ; ctors := ms.ctors |> : CL_MemberShape)) in
                       if r then
                         xdo_jp ()
                       else
                         CL_FueledM_bind
                           (CL_FueledM_throw
                              (CL_CheckError_invalid
                                 (CL_Str "direct sum: a type former's declared type and its reduct differ")))
                           (\(xr1:unit). xdo_jp xr1))))
    else
      CL_FueledM_pure ms
End

(* Lean: ConLeche.reduceMembers  Kernel_Inductives_BlockTail.lean:138 *)
Definition CL_reduceMembers_CheckM_def:
  (CL_reduceMembers_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_MemberShape list -> (CL_CheckError, CL_MemberShape list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    [] =
    CL_Except_ok [] /\
  (CL_reduceMembers_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_MemberShape list -> (CL_CheckError, CL_MemberShape list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_Except_bind (CL_reduceMember_CheckM ops env ms nP) (\(ms':CL_MemberShape).
    CL_Except_bind (CL_reduceMembers_CheckM ops env nP rest) (\(rest':CL_MemberShape list).
    CL_Except_ok (ms' :: rest')))
End

Definition CL_reduceMembers_FueledM_def:
  (CL_reduceMembers_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_MemberShape list -> num -> (CL_CheckError, CL_MemberShape list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    [] =
    CL_FueledM_pure [] /\
  (CL_reduceMembers_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_MemberShape list -> num -> (CL_CheckError, CL_MemberShape list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_FueledM_bind (CL_reduceMember_FueledM ops env ms nP)
      (\(ms':CL_MemberShape).
         CL_FueledM_bind (CL_reduceMembers_FueledM ops env nP rest)
           (\(rest':CL_MemberShape list). CL_FueledM_pure (ms' :: rest')))
End

(* Lean: ConLeche.checkBlock  Kernel_Inductives_BlockTail.lean:147 *)
Definition CL_checkBlock_CheckM_def:
  (CL_checkBlock_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantInfo list -> CL_BlockShape -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (block:CL_ConstantInfo list)
    (p0:CL_BlockShape) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      CL_Except_bind (CL_reduceMembers_CheckM ops env p0.nP p0.members) (\(ms:CL_MemberShape list).
                      CL_Except_bind (CL_checkBlockPass_CheckM ops env
                           (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)
                           (CL_blockIsRec p0)) (\(q:CL_Env CL_BlockPass).
                      CL_Except_bind (CL_unwrapOr_CheckM (CL_blockTables p0 p0.members)
                           (CL_CheckError_internal (CL_Str "direct structure: projection bodies"))) (\(Q:CL_ProjTable list).
                      CL_Except_bind (CL_checkBlockTail_CheckM ops block q Q) (\(xr2:unit).
                      CL_Except_ok (CL_Env_pushDelta env (CL_blockConstants p0) Q)))))) in
             if ~MEM CL_boolTrueName (CL_BlockShape_memberNames p0) /\
                ~MEM CL_boolFalseName (CL_BlockShape_memberNames p0) then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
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
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "direct rec: duplicate constructor"))) (\(xr:unit).
      xdo_jp xr)
End
