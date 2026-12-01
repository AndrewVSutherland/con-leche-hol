Theory CL3_Verify_Cached_BlockRunC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_SumInstall CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CL_Verify_Shift_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Cached_CheckerC_1 CL3_Verify_Cached_BridgeCS4_1 CL3_Verify_Cached_SimCS_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_Cached_BridgeCSDecl_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_CheckerBase_1
  CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2 CL3_Verify_Cached_BlockRunC_3
  CL3_Verify_Cached_BlockRunC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.SimG  Verify_Cached_BlockRunC.lean:220 *)
Definition CL_Cached_SimG_def:
  (CL_Cached_SimG : (CL_Cached_CState -> bool) -> (CL_Cached_CState -> bool) -> ('beta -> 'alpha -> bool) -> (CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) -> (num -> (CL_CheckError, 'alpha) CL_Except) -> bool)
    (Pre:CL_Cached_CState -> bool)
    (Post:CL_Cached_CState -> bool)
    (P:'beta -> 'alpha -> bool)
    (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except)
    (p:num -> (CL_CheckError, 'alpha) CL_Except) <=>
    !(s0:CL_Cached_CState).
      Pre s0 ==>
      (!(v':'beta) (s':CL_Cached_CState).
         c s0 = CL_Except_ok (v', s') ==>
         Post s' /\ (?(v:'alpha). P v' v /\ (?(FF:num). p FF = CL_Except_ok v)))
End

(* Lean: ConLeche.Cached.ruleR_infer_simG  Verify_Cached_BlockRunC.lean:226 *)
Theorem CL_Cached_ruleR_infer_simG:
  !(envR:CL_Env).
    CL_EnvWF envR ==>
    (!(envT:CL_Env) (d:num) (e:CL_Expr).
       CL_Expr_WScoped d e ==>
       CL_Cached_SimG (CL_Cached_CSOK CL_CheckMode_verified F envR)
         (CL_Cached_CSOK CL_CheckMode_verified F envT)
         (CL_Cached_RelEC d)
         ((CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR)).inferType envR d e)
         ((CL_fueledOpsM CL_CheckMode_verified).inferType envR d e))
Proof
  rw [CL_Cached_SimG_def, CL_Cached_sharedOpsRuleR_def] >>
  gvs [CL_StateT_bind_ok, CL_Cached_flushC_run, CL_StateT_pure_apply] >>
  ‘CL_Cached_CSOK CL_CheckMode_verified F envR (CL_Cached_CState_flushed s0)’ by
    metis_tac [CL_Cached_CSOK_residue, CL_Cached_flushC_csok] >>
  drule CL_Cached_opI_spec >>
  disch_then (qspec_then ‘CL_Cached_CState_flushed s0’ mp_tac) >>
  simp [CL_Triple_CheckCM_run, CL_Cached_Runs_def] >>
  metis_tac [CL_Cached_relEC_diag, CL_Cached_CSOK_residue, CL_Cached_flushC_csok]
QED

(* Lean: ConLeche.Cached.consBlockRecsBare_eq_consBlockRecs  Verify_Cached_BlockRunC.lean:252 *)
Theorem CL_Cached_consBlockRecsBare_eq_consBlockRecs:
  !(q:CL_BlockShape) (m:num) (cvRas:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_consBlockRecsBare q m cvRas env =
      CL_consBlockRecs q m (MAP (\(c:CL_ConstantVal # num). (FST c, ([], (SND c, [])))) cvRas) env
Proof
  rpt gen_tac >> qid_spec_tac ‘env’ >> qid_spec_tac ‘m’ >> Induct_on ‘cvRas’
  >- simp [CL_consBlockRecsBare_def, CL_consBlockRecs_def] >>
  rpt gen_tac >> rename1 ‘CL_consBlockRecsBare q m (c::cs) env = _’ >>
  PairCases_on ‘c’ >> simp [CL_consBlockRecsBare_def, CL_consBlockRecs_def, CL_sumRules_def]
QED

(* Lean: ConLeche.Cached.envWF_consBlockRecsBare  Verify_Cached_BlockRunC.lean:264 *)
Theorem CL_Cached_envWF_consBlockRecsBare:
  !(q:CL_BlockShape) (cvRas:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantVal # num).
       MEM c cvRas ==>
       ~CL_Expr_hasFvar (FST c).type /\
       CL_Expr_allLevelParamsDefined (FST c).levelParams (FST c).type /\
       CL_Expr_constsResolve env (FST c).type /\
       CL_Expr_looseBVarsBounded 0 (FST c).type) ==>
    (!(c:CL_ConstantVal # num). MEM c cvRas ==> CL_LitShapeAt (FST c)) ==>
    CL_EnvWF (CL_consBlockRecsBare q 0 cvRas env)
Proof
  rw [CL_Cached_consBlockRecsBare_eq_consBlockRecs] >>
  irule CL_envWF_consBlockRecs >>
  rw [MEM_MAP, oEL_EQ_EL, EL_MAP] >> gvs [] >> res_tac
QED

(* Lean: ConLeche.Cached.checkBlockTablesS_run  Verify_Cached_BlockRunC.lean:286 *)
Theorem CL_Cached_checkBlockTablesS_run:
  !(env:CL_Env) (Q:CL_ProjTable list) (s0:CL_Cached_CState) (u:unit) (s':CL_Cached_CState).
    CL_checkBlockTables_CheckCM env Q s0 = CL_Except_ok (u, s') ==>
    s' = s0 /\ CL_checkBlockTables_CheckM env Q = CL_Except_ok ()
Proof
  gen_tac >> Induct_on ‘Q’
  >- simp [CL_checkBlockTables_CheckCM_def, CL_checkBlockTables_CheckM_def, CL_StateT_pure_apply] >>
  rw [CL_checkBlockTables_CheckCM_def, CL_StateT_bind_ok,
      CL_checkBlockTables_CheckM_def] >>
  drule CL_Cached_checkStructProjTableS_run >> strip_tac >> gvs [CL_Except_bind_simps] >>
  res_tac
QED

Theorem mem_has_oel[local]:
  !x l. MEM x l ==> ?i. oEL i l = SOME x
Proof
  metis_tac [MEM_EL, oEL_EQ_EL]
QED

Theorem block_ctors_run_member[local]:
  CL_BlockCtorsRun mode FF env0 env q l sortsss /\ MEM ms l ==>
  ?sortss. CL_SumCtorsRun mode FF env0 env ms.cvT.name (CL_BlockShape_lps q)
    q.nP ms.nIdx q.resSort q.isProp q.large ms.cvT ms.ctors ms.ctors sortss
Proof
  rw [CL_BlockCtorsRun_def] >> metis_tac [mem_has_oel]
QED

Theorem sum_ctors_run_member_scoped[local]:
  CL_SumCtorsRun mode FF env0 env TT lps nP nIdx resSort isProp large cvTa cs cs sortss /\
    MEM c cs ==> CL_Expr_WScoped 0 (FST c).type
Proof
  rw [CL_SumCtorsRun_def] >>
  irule CL_Expr_WScoped_of_not_hasFvar >>
  metis_tac [mem_has_oel, CL_direct_sum_ctor_typeWF]
QED

(* Lean: ConLeche.Cached.checkBlockCtors_types  Verify_Cached_BlockRunC.lean:305 *)
Theorem CL_Cached_checkBlockCtors_types:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (q:CL_BlockShape) (FF:num) (l:CL_MemberShape list).
    CL_checkBlockCtors_CheckM (CL_fueledOps mode FF) env0 env q l = CL_Except_ok () ==>
    (!(ctorList:(CL_ConstantVal # num) list).
       MEM ctorList (MAP (\(x:CL_MemberShape). x.ctors) l) ==>
       (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_Expr_WScoped 0 (FST c).type))
Proof
  rw [MEM_MAP] >>
  drule_then strip_assume_tac CL_checkBlockCtors_inv >>
  drule_all_then strip_assume_tac block_ctors_run_member >>
  metis_tac [sum_ctors_run_member_scoped]
QED
