Theory CL3_Verify_Inductives_BlockWF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT3_Kernel_Inductives_BlockInstall CLT_Verify_EnvWF CLT_Kernel_Level
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Error CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockTail
  CLT3_Kernel_Env CLT3_Kernel_CheckerBase CLT3_Kernel_Level CLT3_Kernel_Inductives_StructParts
  CL_Kernel_ExprOps_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_BridgeWfImp_1 CL3_Verify_Extend_Inversions_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Inductives_StructInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.envWF_cons_blockInd  Verify_Inductives_BlockWF.lean:52 *)
Theorem CL_envWF_cons_blockInd:
  !(p1:CL_BlockShape) (isRec:bool) (i:num) (env:CL_Env) (cvTa:CL_ConstantVal).
    CL_EnvWF env ==>
    ~CL_Expr_hasFvar cvTa.type ==>
    CL_Expr_allLevelParamsDefined cvTa.levelParams cvTa.type ==>
    CL_Expr_constsResolve env cvTa.type ==>
    CL_Expr_looseBVarsBounded 0 cvTa.type ==>
    CL_LitShapeAt cvTa ==>
    ((CL_blockCapsAt p1 i isRec).neverZero ==> CL_PropWhen_isNever (CL_formerZ cvTa)) ==>
    CL_EnvWF
      <| consts := (CL_ConstantInfo_indInfo cvTa (CL_blockCapsAt p1 i isRec) :: env.consts) ;
         tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_EnvWF_cons >>
  gvs [CL_LitShapeAt_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def,
       CL_ConstantInfo_toConstantVal_def] >>
  irule CL_structConstWF >>
  simp [CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.blockCapsAt_neverZero  Verify_Inductives_BlockWF.lean:66 *)
Theorem CL_blockCapsAt_neverZero:
  !(p:CL_BlockShape) (i:num) (isRec:bool).
    (CL_blockCapsAt p i isRec).neverZero <=>
      CL_PropWhen_isNever (CL_formerZ (CL_List_getD p.members i CL_instInhabitedMemberShape).declared)
Proof
  rpt gen_tac >> simp [CL_blockCapsAt_def] >>
  Cases_on `(CL_List_getD p.members i CL_instInhabitedMemberShape).ctors` >> simp [] >>
  Cases_on `t` >> simp []
QED

(* Lean: ConLeche.envWF_consBlockInds  Verify_Inductives_BlockWF.lean:72 *)
Theorem CL_envWF_consBlockInds:
  !(p1:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (i:num) (env:CL_Env).
    CL_EnvWF env ==>
    (!(cvTa:CL_ConstantVal).
       MEM cvTa formers ==>
       ~CL_Expr_hasFvar cvTa.type /\
       CL_Expr_allLevelParamsDefined cvTa.levelParams cvTa.type /\
       CL_Expr_constsResolve env cvTa.type /\
       CL_Expr_looseBVarsBounded 0 cvTa.type /\
       CL_LitShapeAt cvTa) ==>
    (!(j:num) (cvTa:CL_ConstantVal).
       oEL j formers = SOME cvTa ==>
       (CL_blockCapsAt p1 (i + j) isRec).neverZero ==>
       CL_PropWhen_isNever (CL_formerZ cvTa)) ==>
    CL_EnvWF (CL_consBlockInds p1 isRec formers i env)
Proof
  ntac 2 gen_tac >> Induct_on `formers` >> simp [CL_consBlockInds_def] >>
  rpt gen_tac >> rpt disch_tac >> first_x_assum irule >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!cv:CL_ConstantVal. _` (qspec_then `cvTa` mp_tac) >>
      simp [] >> metis_tac [CL_Expr_constsResolve_mono])
  >- (rpt strip_tac >>
      `(i + 1) + j = i + SUC j` by simp [ADD_CLAUSES, GSYM ADD1] >>
      qpat_x_assum `!k:num. _` (qspecl_then [`SUC j`, `cvTa`] mp_tac) >>
      fs [oEL_def, ADD1]) >>
  irule CL_envWF_cons_blockInd >>
  qpat_x_assum `!j:num. _` (qspecl_then [`0`, `h`] mp_tac) >>
  qpat_x_assum `!cv:CL_ConstantVal. _` (qspec_then `h` mp_tac) >>
  simp [oEL_def]
QED

(* Lean: ConLeche.MemberDeclaredWF  Verify_Inductives_BlockWF.lean:96 *)
Definition CL_MemberDeclaredWF_def:
  (CL_MemberDeclaredWF : CL_Env -> CL_MemberShape -> bool) (env:CL_Env) (ms:CL_MemberShape) <=>
    ms.declared = ms.cvT \/
    ~CL_Expr_hasFvar ms.declared.type /\
    CL_Expr_allLevelParamsDefined ms.declared.levelParams ms.declared.type /\
    CL_Expr_constsResolve env ms.declared.type /\
    CL_Expr_looseBVarsBounded 0 ms.declared.type /\
    CL_LitShapeAt ms.declared
End

(* Lean: ConLeche.MemberAt.declaredWF  Verify_Inductives_BlockWF.lean:104 *)
Theorem CL_MemberAt_declaredWF:
  !(FF:num) (env:CL_Env) (nP:num) (m:CL_MemberShape). CL_MemberAt FF env nP m ==> CL_MemberDeclaredWF env m
Proof
  rw [CL_MemberAt_def, CL_MemberDeclaredWF_def] >>
  metis_tac [CL_checkConstantVal_typeWF, CL_checkConstantVal_litShapeAt]
QED

Theorem blockWF_checked_val:
  !mode FF env cv.
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv F F F = CL_Except_ok () ==>
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    CL_Expr_looseBVarsBounded 0 cv.type /\ CL_LitShapeAt cv
Proof
  metis_tac [CL_checkConstantVal_typeWF, CL_checkConstantVal_litShapeAt]
QED

(* Lean: ConLeche.checkBlockInds_declaredFacts  Verify_Inductives_BlockWF.lean:112 *)
Theorem CL_checkBlockInds_declaredFacts:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    (!(ms:CL_MemberShape). MEM ms p.members ==> CL_MemberDeclaredWF env ms) ==>
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (!(cv:CL_ConstantVal).
       MEM cv (MAP (\(x:CL_MemberShape). x.declared) p.members) ==>
       ~CL_Expr_hasFvar cv.type /\
       CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
       CL_Expr_constsResolve env cv.type /\
       CL_Expr_looseBVarsBounded 0 cv.type /\
       CL_LitShapeAt cv) /\
    (!(cvTa:CL_ConstantVal). MEM cvTa (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cvTa.type)
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_then assume_tac CL_checkBlockInds_checked >>
  `!ms. MEM ms p.members ==>
        ~CL_Expr_hasFvar ms.cvT.type /\
        CL_Expr_allLevelParamsDefined ms.cvT.levelParams ms.cvT.type /\
        CL_Expr_constsResolve env ms.cvT.type /\
        CL_Expr_looseBVarsBounded 0 ms.cvT.type /\ CL_LitShapeAt ms.cvT` by
    metis_tac [blockWF_checked_val] >>
  simp [CL_BlockShape_formers_def, MEM_MAP] >> conj_tac
  >- (rpt strip_tac >> gvs [] >> metis_tac [CL_MemberDeclaredWF_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.blockInds_neverZero  Verify_Inductives_BlockWF.lean:163 *)
Theorem CL_blockInds_neverZero:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (!(j:num) (cvS:CL_ConstantVal).
       oEL j (MAP (\(x:CL_MemberShape). x.declared) p.members) = SOME cvS ==>
       (CL_blockCapsAt p1 j isRec).neverZero ==>
       CL_PropWhen_isNever (CL_formerZ cvS))
Proof
  rpt strip_tac >> drule_then strip_assume_tac CL_checkBlockInds_shape >>
  qpat_x_assum `p.members = _` kall_tac >>
  gvs [CL_blockCapsAt_neverZero, CL_BlockShape_withSort_def, CLT_PreludeTheory.CL_List_getD_def,
       oEL_EQ_EL, EL_MAP, oEL_THM, CLT_PreludeTheory.CL_Option_getD_def]
QED

Theorem blockWF_oEL_mem:
  (!xs i x. oEL i xs = SOME x ==> MEM x xs) /\
  (!xs x. MEM x xs ==> ?i. oEL i xs = SOME x)
Proof
  simp [oEL_EQ_EL, MEM_EL] >> metis_tac []
QED

(* Lean: ConLeche.checkBlockInds_cons_envWF  Verify_Inductives_BlockWF.lean:182 *)
Theorem CL_checkBlockInds_cons_envWF:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    (!(ms:CL_MemberShape). MEM ms p.members ==> CL_MemberDeclaredWF env ms) ==>
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (!(j:num) (cvS:CL_ConstantVal).
       oEL j (MAP (\(x:CL_MemberShape). x.declared) p.members) = SOME cvS ==>
       (!(env':CL_Env).
          CL_EnvWF env' ==>
          CL_Expr_constsResolve env' cvS.type ==>
          CL_EnvWF
            <| consts := (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 j isRec) :: env'.consts) ;
               tables := env'.tables |>))
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_all_then strip_assume_tac CL_checkBlockInds_declaredFacts >>
  drule_then assume_tac CL_blockInds_neverZero >>
  rpt strip_tac >>
  `MEM cvS (MAP (\x:CL_MemberShape. x.declared) p.members)` by
    metis_tac [CONJUNCT1 blockWF_oEL_mem] >>
  irule CL_envWF_cons_blockInd >> metis_tac []
QED

(* Lean: ConLeche.direct_block_inds_wf  Verify_Inductives_BlockWF.lean:195 *)
Theorem CL_direct_block_inds_wf:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
       (!(ms:CL_MemberShape). MEM ms p.members ==> CL_MemberDeclaredWF env ms) ==>
       CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
       CL_EnvWF envI /\
       (!(cvTa:CL_ConstantVal). MEM cvTa (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cvTa.type))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  drule_all_then strip_assume_tac CL_checkBlockInds_declaredFacts >>
  drule_then assume_tac CL_blockInds_neverZero >>
  drule_then strip_assume_tac CL_checkBlockInds_shape >>
  qpat_x_assum `p.members = _` kall_tac >>
  qpat_x_assum `p1 = _` kall_tac >>
  conj_tac >-
    (qpat_x_assum `envI = _` SUBST1_TAC >>
     irule CL_envWF_consBlockInds >> simp [] >> rpt strip_tac >> metis_tac []) >>
  first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.constsResolve_consSumCtors  Verify_Inductives_BlockWF.lean:210 *)
Theorem CL_constsResolve_consSumCtors:
  !(nP:num) (TT:CL_Name) (e:CL_Expr) (ctorList:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_Expr_constsResolve env e ==> CL_Expr_constsResolve (CL_consSumCtors nP TT ctorList env) e
Proof
  ntac 3 gen_tac >> Induct_on `ctorList` >>
  simp [CL_consSumCtors_def] >> metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.envWF_consBlockCtors  Verify_Inductives_BlockWF.lean:219 *)
Theorem CL_envWF_consBlockCtors:
  !(nP:num) (groups:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(g:CL_Name # (CL_ConstantVal # num) list).
       MEM g groups ==>
       (!(c:CL_ConstantVal # num).
          MEM c (SND g) ==>
          ~CL_Expr_hasFvar (FST c).type /\
          CL_Expr_allLevelParamsDefined (FST c).levelParams (FST c).type /\
          CL_Expr_constsResolve env (FST c).type /\
          CL_Expr_looseBVarsBounded 0 (FST c).type /\
          CL_LitShapeAt (FST c) /\
          (?(us:CL_Level list). CL_Expr_getAppFn (CL_Expr_piResult (FST c).type) = CL_Expr_const (FST g) us))) ==>
    CL_EnvWF (CL_consBlockCtors nP groups env)
Proof
  gen_tac >> Induct_on `groups` >> simp [CL_consBlockCtors_def] >>
  Cases_on `h` >> simp [CL_consBlockCtors_def] >>
  rpt gen_tac >> rpt disch_tac >> first_x_assum irule >>
  conj_tac
  >- (rpt strip_tac >> metis_tac [CL_constsResolve_consSumCtors]) >>
  irule CL_envWF_consSumCtors >> simp [] >>
  first_x_assum (qspec_then `(q,r)` mp_tac) >> simp []
QED

Theorem blockWF_ctor_run:
  !mode FF env0 env q l sortsss ms c.
    CL_BlockCtorsRun mode FF env0 env q l sortsss ==>
    MEM ms l ==> MEM c ms.ctors ==>
    ?sorts. CL_SumCtorRun mode FF env0 env ms.cvT.name (CL_BlockShape_lps q)
      q.nP ms.nIdx q.resSort q.isProp q.large (FST c) (SND c) ms.cvT (FST c) sorts
Proof
  rpt gen_tac >> rpt disch_tac >>
  fs [CL_BlockCtorsRun_def] >>
  `?i. oEL i l = SOME ms` by metis_tac [blockWF_oEL_mem] >>
  first_x_assum (qspecl_then [`i`, `ms`] mp_tac) >>
  simp [CL_SumCtorsRun_def] >> strip_tac >>
  `?j. oEL j ms.ctors = SOME c` by metis_tac [blockWF_oEL_mem] >>
  metis_tac []
QED

(* Lean: ConLeche.direct_block_ctors_wf  Verify_Inductives_BlockWF.lean:238 *)
Theorem CL_direct_block_ctors_wf:
  !(mode:CL_CheckMode) (env0:CL_Env) (env1:CL_Env).
    CL_EnvWF env1 ==>
    (!(q:CL_BlockShape) (l:CL_MemberShape list) (sortsss:CL_Level list list list) (nP:num) (FF:num).
       CL_BlockCtorsRun mode FF env0 env1 q l sortsss ==>
       CL_EnvWF (CL_consBlockCtors nP (MAP (\(ms:CL_MemberShape). (ms.cvT.name, ms.ctors)) l) env1))
Proof
  rpt strip_tac >> irule CL_envWF_consBlockCtors >>
  simp [] >> rpt gen_tac >> simp [MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs [] >>
  drule_all_then strip_assume_tac blockWF_ctor_run >>
  drule_then strip_assume_tac CL_direct_sum_ctor_typeWF >>
  drule_then strip_assume_tac CL_SumCtorRun_head >> simp []
QED

(* Lean: ConLeche.checkBlockCtors_fresh  Verify_Inductives_BlockWF.lean:257 *)
Theorem CL_checkBlockCtors_fresh:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (q:CL_BlockShape) (FF:num) (l:CL_MemberShape list) (sortsss:CL_Level list list list).
    CL_BlockCtorsRun mode FF env0 env q l sortsss ==>
    (!(ctorList:(CL_ConstantVal # num) list).
       MEM ctorList (MAP (\(x:CL_MemberShape). x.ctors) l) ==>
       (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_Env_findQ env (FST c).name = NONE))
Proof
  simp [MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs [] >>
  drule_all_then strip_assume_tac blockWF_ctor_run >>
  fs [CL_SumCtorRun_def] >> metis_tac [CL_checkConstantVal_inv]
QED

(* Lean: ConLeche.ConstWF.mono  Verify_Inductives_BlockWF.lean:291 *)
Theorem CL_ConstWF_mono:
  !(envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    (!(c:CL_ConstantInfo). CL_ConstWF envA c ==> CL_ConstWF envB c)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  drule_then assume_tac CL_Expr_constsResolve_of_find >>
  Cases_on `c` >> simp [CL_ConstWF_def, CL_NestedRead_def] >> metis_tac []
QED
