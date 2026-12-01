Theory CL3_Verify_Inductives_BlockInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Name CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_Expr CLT3_Kernel_Inductives_SumInstall CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockTail
  CLT_Kernel_CoreDefs CL3_Verify_ExceptBind_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3
  CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_Inductives_BlockInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockMemberAt_name:
  !FF env nP m. CL_MemberAt FF env nP m ==> m.cvT.name = m.declared.name
Proof
  simp [CL_MemberAt_def]
QED

(* Lean: ConLeche.reduceMembers_inv  Verify_Inductives_BlockInv.lean:277 *)
Theorem CL_reduceMembers_inv:
  !(FF:num) (env:CL_Env) (nP:num) (l:CL_MemberShape list) (l':CL_MemberShape list).
    (!(m:CL_MemberShape). MEM m l ==> m.declared = m.cvT) ==>
    CL_reduceMembers_CheckM (CL_fueledOps CL_CheckMode_verified FF) env nP l = CL_Except_ok l' ==>
    (!(m:CL_MemberShape). MEM m l' ==> CL_MemberAt FF env nP m) /\
    MAP (\(x:CL_MemberShape). x.declared) l' = MAP (\(x:CL_MemberShape). x.declared) l /\
    MAP (\(x:CL_MemberShape). x.cvT.name) l' = MAP (\(x:CL_MemberShape). x.cvT.name) l /\
    MAP (\(x:CL_MemberShape). x.nIdx) l' = MAP (\(x:CL_MemberShape). x.nIdx) l /\
    MAP (\(x:CL_MemberShape). x.ctors) l' = MAP (\(x:CL_MemberShape). x.ctors) l
Proof
  ntac 3 gen_tac >> Induct_on `l` >>
  simp [CL_reduceMembers_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac [CL_reduceMember_inv, blockMemberAt_name]
QED

(* Lean: ConLeche.checkBlockInds_members  Verify_Inductives_BlockInv.lean:303 *)
Theorem CL_checkBlockInds_members:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    p1.members = p.members
Proof
  rpt strip_tac >> drule CL_checkBlockInds_shape >>
  strip_tac >> simp [CL_BlockShape_withSort_def]
QED

Theorem blockTele_ok:
  !mode FF env nP ms x.
    CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms = CL_Except_ok x ==>
    FST x = ms.cvT /\
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env ms.cvT F F F = CL_Except_ok ()
Proof
  simp [CL_checkBlockTele_CheckM_def, CL_Except_bind_ok, pairTheory.EXISTS_PROD,
        CL_Except_bind_simps] >>
  rpt strip_tac >> gvs [] >>
  drule CL_checkSumTele_shape >> strip_tac >>
  drule CL_unwrapOr_ok >> strip_tac >> gvs []
QED

Theorem blockTeles_ok:
  !mode FF env nP l cvs.
    CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env nP l = CL_Except_ok cvs ==>
    MAP FST cvs = MAP (\m:CL_MemberShape. m.cvT) l /\
    (!ms. MEM ms l ==>
      CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env ms.cvT F F F = CL_Except_ok ())
Proof
  ntac 4 gen_tac >> Induct_on `l` >>
  simp [CL_checkBlockTeles_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac [blockTele_ok]
QED

(* Lean: ConLeche.checkBlockInds_teles  Verify_Inductives_BlockInv.lean:311 *)
Theorem CL_checkBlockInds_teles:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (FF:num) (ms0:CL_MemberShape) (rest:CL_MemberShape list) (cvTa0:CL_ConstantVal) (s0:CL_Level) (cvs:(CL_ConstantVal # CL_Level) list).
    p.members = ms0 :: rest ==>
    CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env p.nP ms0 = CL_Except_ok (cvTa0, s0) ==>
    CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env p.nP rest = CL_Except_ok cvs ==>
    cvTa0 :: MAP (\(x:CL_ConstantVal # CL_Level). FST x) cvs = CL_BlockShape_formers p
Proof
  rw [CL_BlockShape_formers_def] >> metis_tac [blockTele_ok, blockTeles_ok, pairTheory.FST]
QED

(* Lean: ConLeche.checkBlockInds_checked  Verify_Inductives_BlockInv.lean:354 *)
Theorem CL_checkBlockInds_checked:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (!(ms:CL_MemberShape).
       MEM ms p.members ==>
       CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env ms.cvT F F F = CL_Except_ok ())
Proof
  rpt strip_tac >> drule CL_checkBlockInds_shape >> strip_tac >>
  gvs [] >> metis_tac [blockTele_ok, blockTeles_ok]
QED

(* Lean: ConLeche.BlockCtorsRun  Verify_Inductives_BlockInv.lean:390 *)
Definition CL_BlockCtorsRun_def:
  (CL_BlockCtorsRun : CL_CheckMode -> num -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Level list list list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env0:CL_Env)
    (env:CL_Env)
    (q:CL_BlockShape)
    (l:CL_MemberShape list)
    (sortsss:CL_Level list list list) <=>
    LENGTH sortsss = LENGTH l /\
    (!(i:num) (ms:CL_MemberShape).
       oEL i l = SOME ms ==>
       (?(sortss:CL_Level list list).
          oEL i sortsss = SOME sortss /\
          CL_SumCtorsRun mode FF env0 env ms.cvT.name (CL_BlockShape_lps q) q.nP ms.nIdx q.resSort q.isProp
            q.large
            ms.cvT
            ms.ctors
            ms.ctors
            sortss))
End

(* Lean: ConLeche.checkBlockCtors_inv  Verify_Inductives_BlockInv.lean:402 *)
Theorem CL_checkBlockCtors_inv:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (q:CL_BlockShape) (FF:num) (l:CL_MemberShape list).
    CL_checkBlockCtors_CheckM (CL_fueledOps mode FF) env0 env q l = CL_Except_ok () ==>
    (?(sortsss:CL_Level list list list). CL_BlockCtorsRun mode FF env0 env q l sortsss)
Proof
  ntac 5 gen_tac >> Induct_on `l` >-
    (disch_tac >> qexists_tac `[]` >> simp [CL_BlockCtorsRun_def, oEL_def]) >>
  simp [CL_checkBlockCtors_CheckM_def, CL_Except_bind_ok] >> rpt strip_tac >>
  drule CL_checkSumCtors_inv >> strip_tac >> first_x_assum drule >> strip_tac >>
  fs [CL_BlockCtorsRun_def] >> qexists_tac `sortss::sortsss` >>
  simp [] >> Cases_on `i` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.checkBlockPass_inv  Verify_Inductives_BlockInv.lean:427 *)
Theorem CL_checkBlockPass_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (p0:CL_BlockShape) (isRec:bool) (q:CL_Env CL_BlockPass) (FF:num).
    CL_checkBlockPass_CheckM (CL_fueledOps mode FF) env p0 isRec = CL_Except_ok q ==>
    (?(sortsss:CL_Level list list list) (nfs:CL_Expr list list) (ctx:CL_NestCtx) (holes:CL_Expr list) (pos:CL_NestState) (st:CL_NestState).
       CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p0 isRec = CL_Except_ok (q.env1, q.p) /\
       CL_BlockCtorsRun mode FF q.env1 q.env1 q.p q.p.members sortsss /\
       CL_blockNestCtx_CheckM q.p (CL_Env_findQ q.env1) = CL_Except_ok (ctx, holes) /\
       CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) (CL_mkFEnv q.env1) q.p ctx.params =
         CL_Except_ok (q.rd, q.cls) /\
       CL_PositivityRun (CL_fueledOps mode FF) q.env1 (CL_Env_findQ q.env1) q.p q.kinds nfs pos /\
       CL_nestSeeds_CheckM (CL_fueledOps mode FF) q.env1 ctx (CL_classSeeds ctx holes q.cls) pos =
         CL_Except_ok st /\
       q.params = ctx.params /\
       q.tbl = st.ctorNfs)
Proof
  simp [CL_checkBlockPass_CheckM_def, CL_Except_bind_ok, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> gvs [] >>
  drule CL_checkBlockCtors_inv >> strip_tac >>
  simp [CL_PositivityRun_def] >> metis_tac []
QED

(* Lean: ConLeche.BlockIdxSortsRun  Verify_Inductives_BlockInv.lean:467 *)
Definition CL_BlockIdxSortsRun_def:
  (CL_BlockIdxSortsRun : CL_CheckMode -> num -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Level list list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env1:CL_Env)
    (q:CL_BlockShape)
    (l:CL_MemberShape list)
    (isorts:CL_Level list list) <=>
    LENGTH isorts = LENGTH l /\
    (!(i:num) (ms:CL_MemberShape).
       oEL i l = SOME ms ==>
       (?(is:CL_Level list) (tfvs:CL_Expr list) (trest:CL_Expr).
          oEL i isorts = SOME is /\
          CL_openPisAtFvars (q.nP + ms.nIdx) ms.cvT.type 0 = SOME (tfvs, trest) /\
          CL_FieldSorts mode FF env1 T F q.resSort q.nP (DROP q.nP tfvs) [] ms.nIdx is))
End

(* Lean: ConLeche.checkBlockIdxSorts_inv  Verify_Inductives_BlockInv.lean:477 *)
Theorem CL_checkBlockIdxSorts_inv:
  !(mode:CL_CheckMode) (env1:CL_Env) (q:CL_BlockShape) (FF:num) (l:CL_MemberShape list).
    CL_checkBlockIdxSorts_CheckM (CL_fueledOps mode FF) env1 q l = CL_Except_ok () ==>
    (?(isorts:CL_Level list list). CL_BlockIdxSortsRun mode FF env1 q l isorts)
Proof
  ntac 4 gen_tac >> Induct_on `l` >-
    (disch_tac >> qexists_tac `[]` >> simp [CL_BlockIdxSortsRun_def, oEL_def]) >>
  simp [CL_checkBlockIdxSorts_CheckM_def, CL_Except_bind_ok, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> drule CL_unwrapOr_ok >> strip_tac >>
  drule CL_checkStructFieldSortsI_inv >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  fs [CL_BlockIdxSortsRun_def] >> qexists_tac `sorts::isorts` >>
  simp [] >> Cases_on `i` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.checkBlockTables_inv  Verify_Inductives_BlockInv.lean:506 *)
Theorem CL_checkBlockTables_inv:
  !(env:CL_Env) (Q:CL_ProjTable list).
    CL_checkBlockTables_CheckM env Q = CL_Except_ok () ==>
    (!(t:CL_ProjTable). MEM t Q ==> CL_checkStructProjTable_CheckM t env = CL_Except_ok ())
Proof
  gen_tac >> Induct_on `Q` >>
  simp [CL_checkBlockTables_CheckM_def, CL_Except_bind_ok] >> metis_tac []
QED
