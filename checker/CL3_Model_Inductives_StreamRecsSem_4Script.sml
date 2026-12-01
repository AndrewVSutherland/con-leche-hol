Theory CL3_Model_Inductives_StreamRecsSem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1
  CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_CheckerBase
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CLT_SetTheory_Derive_Pt CLT3_Kernel_FEnv CL_SetTheory_Derive_TypeU_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Extend_Inversions_1
  CL3_Model_CtxOkKit_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Kernel_CheckerBase_1
  CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
  CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Model_Inductives_StreamRecsSem_1 CL3_Model_Inductives_StreamRecsSem_2
  CL3_Model_Inductives_StreamRecsSem_3 CL_Verify_InferLeaves_1 CL3_Model_Claims_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem streamClosedCtx[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Expr_fvarLeaves e = [] ==>
  CL_Expr_LeavesBounded e /\ CL_Model_CtxOk L env m phi 0 [] e
Proof
  simp [CL_Expr_LeavesBounded_def] >> metis_tac [CL_Model_CtxOk_nil]
QED

Theorem streamCheckedFormer[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Model_ClaimsAt L env m phi FF /\
  CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env (c:CL_ConstantVal) F F F = CL_Except_ok () ==>
  CL_Expr_WScoped 0 c.type /\ CL_Expr_looseBVarsBounded 0 c.type /\
  CL_Expr_LeavesBounded c.type /\ CL_Model_CtxOk L env m phi 0 [] c.type /\
  (?ta. CL_Verify_denote m env phi 0 c.type = SOME ta /\
        !rho. CL_Model_WellDenotedTy L rho ta)
Proof
  strip_tac >> drule CL_checkConstantVal_inv >> strip_tac >>
  `CL_Expr_WScoped 0 c.type /\ CL_Expr_fvarLeaves c.type = []` by
    metis_tac [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded c.type /\ CL_Model_CtxOk L env m phi 0 [] c.type` by
    metis_tac [streamClosedCtx] >>
  `?ta. CL_Verify_denote m env phi 0 c.type = SOME ta` by
    metis_tac [CL_Model_acceptedReads_of] >>
  `!rho. CL_Semantics_WellDenoted L rho ta /\
         L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L (CL_Level_eval phi u))` by
    metis_tac [CL_Model_ClaimsAt_sortRow, CL_Semantics_Sat_nil] >>
  simp [CL_Model_WellDenotedTy_def] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.storedFormer_sem  Model_Inductives_StreamRecsSem.lean:444 *)
Theorem CL_Model_storedFormer_sem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (a:CL_ConstantVal) (b:CL_ConstantVal).
          CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env a F F F = CL_Except_ok () ==>
          CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env b F F F = CL_Except_ok () ==>
          (CL_fueledOps CL_CheckMode_verified FF).isDefEq env 0 a.type b.type = CL_Except_ok T ==>
          (!(phi:CL_Name -> num).
             ?(Ta:CL_Term_Term) (Tb:CL_Term_Term).
               CL_Verify_denote (FST mp) env phi 0 a.type = SOME Ta /\
               CL_Verify_denote (FST mp) env phi 0 b.type = SOME Tb /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho Ta) /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho Tb) /\
               (!(rho:num -> 'V). CL_Semantics_interp L rho Ta = CL_Semantics_interp L rho Tb))))
Proof
  rpt strip_tac >>
  `CL_isDefEqCore CL_CheckMode_verified F env FF 0 a.type b.type = CL_Except_ok T` by
    fs [CL_fueledOps_def] >>
  `CL_Model_ClaimsAt L env (FST mp) phi FF` by metis_tac [CL_Model_claimsAt_of] >>
  `CL_Expr_WScoped 0 a.type /\ CL_Expr_looseBVarsBounded 0 a.type /\
   CL_Expr_LeavesBounded a.type /\ CL_Model_CtxOk L env (FST mp) phi 0 [] a.type /\
   (?ta. CL_Verify_denote (FST mp) env phi 0 a.type = SOME ta /\
         !rho. CL_Model_WellDenotedTy L rho ta)` by metis_tac [streamCheckedFormer] >>
  `CL_Expr_WScoped 0 b.type /\ CL_Expr_looseBVarsBounded 0 b.type /\
   CL_Expr_LeavesBounded b.type /\ CL_Model_CtxOk L env (FST mp) phi 0 [] b.type /\
   (?tb. CL_Verify_denote (FST mp) env phi 0 b.type = SOME tb /\
         !rho. CL_Model_WellDenotedTy L rho tb)` by metis_tac [streamCheckedFormer] >>
  qexistsl_tac [`ta`,`tb`] >> simp [] >>
  metis_tac [CL_Model_ClaimsAt_defEqRow, CL_Semantics_Sat_nil]
QED

Theorem streamInferClosed[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Model_ClaimsAt L env m phi FF /\
  CL_inferTypeCore CL_CheckMode_verified F env FF 0 e = CL_Except_ok t /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
  CL_Verify_denote m env phi 0 e = SOME ea ==>
  CL_Expr_WScoped 0 e /\ CL_Expr_LeavesBounded e /\ CL_Model_CtxOk L env m phi 0 [] e /\
  CL_Expr_WScoped 0 t /\ CL_Expr_looseBVarsBounded 0 t /\
  CL_Expr_LeavesBounded t /\ CL_Model_CtxOk L env m phi 0 [] t /\
  (?ta. CL_Verify_denote m env phi 0 t = SOME ta /\
        (!rho. CL_Semantics_WellDenoted L rho ea) /\
        (!rho. CL_Model_WellDenotedTy L rho ta) /\
        (!rho. L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)))
Proof
  strip_tac >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_Expr_WScoped 0 e /\ CL_Expr_fvarLeaves e = []` by
    metis_tac [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded e /\ CL_Model_CtxOk L env m phi 0 [] e` by
    metis_tac [streamClosedCtx] >>
  `CL_Expr_WScoped 0 t /\ CL_Expr_looseBVarsBounded 0 t` by
    metis_tac [CL_inferTypeCore_WScoped, CL_inferTypeCore_looseBVars] >>
  `!l. MEM l (CL_Expr_fvarLeaves t) ==> F` by metis_tac [CL_inferTypeCore_fvarLeaves, MEM] >>
  `CL_Expr_fvarLeaves t = []` by (Cases_on `CL_Expr_fvarLeaves t` >> fs [] >> metis_tac []) >>
  `CL_Expr_LeavesBounded t /\ CL_Model_CtxOk L env m phi 0 [] t` by
    metis_tac [streamClosedCtx] >>
  `?ta. CL_Verify_denote m env phi 0 t = SOME ta` by
    metis_tac [CL_Model_ClaimsAt_def, CL_Model_InferReads_def] >>
  simp [] >>
  metis_tac [CL_Model_ClaimsAt_def, CL_Model_InferClaim_def, CL_Semantics_Sat_nil]
QED

Theorem streamRuleAgree[local]:
  CL_ruleAgree_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env) rec ctor lps s g = CL_Except_ok () ==>
  CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s /\ ~CL_Expr_hasFvar g /\
  (?ts tg.
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 s = CL_Except_ok ts /\
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 g = CL_Except_ok tg /\
    CL_isDefEqCore CL_CheckMode_verified F env FF 0 ts tg = CL_Except_ok T /\
    CL_isDefEqCore CL_CheckMode_verified F env FF 0 s g = CL_Except_ok T)
Proof
  strip_tac >>
  mp_tac (MATCH_MP (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`,`CL_mkFEnv env`]
    CL_ruleAgree_inv) CL_FEnv_ok_mkFEnv) >>
  disch_then (qspecl_then [`rec`,`ctor`,`lps`,`s`,`g`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp [CL_fueledOps_def, CL_mkFEnv_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.Model.storedRhs_sem  Model_Inductives_StreamRecsSem.lean:478 *)
Theorem CL_Model_storedRhs_sem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (rec:CL_Name) (ctor:CL_Name) (lps:CL_Name list) (s:CL_Expr) (g:CL_Expr).
          CL_ruleAgree_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env) rec ctor lps s g =
            CL_Except_ok () ==>
          CL_Expr_looseBVarsBounded 0 g ==>
          (!(phi:CL_Name -> num) (Rg:CL_Term_Term).
             CL_Verify_denote (FST mp) env phi 0 g = SOME Rg ==>
             (?(Rs:CL_Term_Term).
                CL_Verify_denote (FST mp) env phi 0 s = SOME Rs /\
                (!(rho:num -> 'V).
                   CL_Semantics_WellDenoted L rho Rs /\
                   CL_Semantics_interp L rho Rs = CL_Semantics_interp L rho Rg)))))
Proof
  rpt strip_tac >> drule streamRuleAgree >> strip_tac >>
  `CL_Model_ClaimsAt L env (FST mp) phi FF` by metis_tac [CL_Model_claimsAt_of] >>
  `?rs. CL_Verify_denote (FST mp) env phi 0 s = SOME rs` by
    metis_tac [CL_Model_acceptedReads_of, CL_Expr_WScoped_of_not_hasFvar,
               CL_Expr_LeavesBounded_of_not_hasFvar] >>
  `CL_Expr_WScoped 0 s /\ CL_Expr_LeavesBounded s /\ CL_Model_CtxOk L env (FST mp) phi 0 [] s /\
   CL_Expr_WScoped 0 ts /\ CL_Expr_looseBVarsBounded 0 ts /\
   CL_Expr_LeavesBounded ts /\ CL_Model_CtxOk L env (FST mp) phi 0 [] ts /\
   (?tsa. CL_Verify_denote (FST mp) env phi 0 ts = SOME tsa /\
          (!rho. CL_Semantics_WellDenoted L rho rs) /\
          (!rho. CL_Model_WellDenotedTy L rho tsa) /\
          (!rho. L.Mem (CL_Semantics_interp L rho rs) (CL_Semantics_interp L rho tsa)))` by
    metis_tac [streamInferClosed] >>
  `CL_Expr_WScoped 0 g /\ CL_Expr_LeavesBounded g /\ CL_Model_CtxOk L env (FST mp) phi 0 [] g /\
   CL_Expr_WScoped 0 tg /\ CL_Expr_looseBVarsBounded 0 tg /\
   CL_Expr_LeavesBounded tg /\ CL_Model_CtxOk L env (FST mp) phi 0 [] tg /\
   (?tga. CL_Verify_denote (FST mp) env phi 0 tg = SOME tga /\
          (!rho. CL_Semantics_WellDenoted L rho Rg) /\
          (!rho. CL_Model_WellDenotedTy L rho tga) /\
          (!rho. L.Mem (CL_Semantics_interp L rho Rg) (CL_Semantics_interp L rho tga)))` by
    metis_tac [streamInferClosed] >>
  qexists_tac `rs` >> simp [] >> gen_tac >>
  `CL_Semantics_Sat L [] rho` by simp [CL_Semantics_Sat_nil] >>
  `CL_Semantics_interp L rho tsa = CL_Semantics_interp L rho tga` by
    metis_tac [CL_Model_ClaimsAt_defEqRow] >>
  `CL_Semantics_interp L rho rs <> CL_SetTheory_pt L ==>
   CL_Semantics_interp L rho Rg <> CL_SetTheory_pt L ==>
   CL_Semantics_interp L rho rs = CL_Semantics_interp L rho Rg` by
    metis_tac [CL_Model_ClaimsAt_def, CL_Model_DefEqClaim_def] >>
  metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt, CL_Model_WellDenotedTy_def]
QED
