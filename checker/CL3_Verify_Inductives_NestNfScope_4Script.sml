Theory CL3_Verify_Inductives_NestNfScope_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_InferLeaves_1
  CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5
  CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Verify_Inductives_NestNfScope_1
  CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkBlockPositivity_nfScoped  Verify_Inductives_NestNfScope.lean:710 *)
Theorem CL_checkBlockPositivity_nfScoped:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env).
    CL_EnvWF env1 ==>
    (!(pp:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
       (!(ms:CL_MemberShape). MEM ms pp.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
       (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers pp) ==> CL_ScB 0 cv.type) ==>
       (!(ctorList:(CL_ConstantVal # num) list).
          MEM ctorList (CL_BlockShape_memberCtors pp) ==>
          (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_ScB 0 (FST c).type)) ==>
       CL_PositivityRun (CL_fueledOps mode FF) env1 (CL_Env_findQ env1) pp kinds nfs pos ==>
       CL_NfStScoped pp.nP pos)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac CL_checkBlockPositivity_inv >>
  drule_then (qspecl_then [`pp`, `fvsP`] mp_tac) CL_nestCtx_ok_of_envWF >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
  `MEM cvTa0 (CL_BlockShape_formers pp)` by
    (Cases_on `CL_BlockShape_formers pp` >> fs [CL_List_headQ_def]) >>
  `CL_ScB 0 cvTa0.type` by metis_tac [] >>
  `!d e w. (CL_fueledOps mode FF).whnf env1 d e = CL_Except_ok w ==>
    CL_Expr_WScoped d e ==> CL_Expr_WScoped d w` by
    (simp [CL_fueledOps_def] >> metis_tac [CL_whnf_WScoped]) >>
  `!d e w. (CL_fueledOps mode FF).whnf env1 d e = CL_Except_ok w ==>
    CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w` by
    (simp [CL_fueledOps_def] >> metis_tac [CL_whnf_looseBVars]) >>
  qspecl_then [`CL_fueledOps mode FF`, `env1`,
    `CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ env1)`] mp_tac
    CL_nestRoot_nfScoped >>
  ntac 4 (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspec_then `holes` mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  impl_tac >- metis_tac [CL_nestCtx_params_scb] >>
  disch_then (qspecl_then [`CL_BlockShape_memberCtors pp`,
    `<| keys := []; active := []; ctorNfs := [] |>`, `outs`, `pos`] mp_tac) >>
  ntac 2 (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  simp [CL_nfStScoped_empty, CL_BlockShape_nestCtx_def]
QED
