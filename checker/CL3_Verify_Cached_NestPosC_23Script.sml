Theory CL3_Verify_Cached_NestPosC_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CL_Verify_Denote_IndFrame_1
  CLT_Kernel_ExprOps CLT3_Kernel_Inductives_BlockInstall CLT_Verify_EnvWF CL_Verify_EnvWF_1 CLT3_Prelude CLT_Kernel_Level CLT_Verify_Shift
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20
  CL3_Verify_Cached_NestPosC_21 CL3_Verify_Cached_NestPosC_22
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.blockNestCtx_ok  Verify_Cached_NestPosC.lean:672 *)
Theorem CL_Cached_blockNestCtx_ok:
  !(env1:CL_Env).
    CL_EnvWF env1 ==>
    (!(p:CL_BlockShape).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
       (!(formers:CL_ConstantVal list).
          (!(cv:CL_ConstantVal). MEM cv formers ==> CL_Expr_WScoped 0 cv.type) ==>
          (!(cv0:CL_ConstantVal).
             CL_List_headQ formers = SOME cv0 ==>
             (!(fvs:CL_Expr list) (body:CL_Expr).
                CL_openPisAtFvars p.nP cv0.type 0 = SOME (fvs, body) ==>
                CL_NestCtxOk (CL_BlockShape_nestCtx p fvs (CL_Env_findQ env1)) /\
                CL_Cached_AllWS p.nP fvs /\
                LENGTH fvs = p.nP))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> rpt conj_tac
  >- (simp [CL_NestCtxOk_def, CL_BlockShape_nestCtx_def] >> conj_tac
      >- (rpt strip_tac >> drule CL_Env_findQ_mem >> strip_tac >>
          qpat_x_assum `CL_EnvWF _` (strip_assume_tac o REWRITE_RULE [CL_EnvWF_def]) >>
          `CL_ConstWF env1 ci` by metis_tac [] >> fs [CL_ConstWF_def])
      >- (simp [MEM_MAP] >> metis_tac []))
  >- (sg `MEM cv0 formers`
      >- (Cases_on `formers` >> gvs [CL_List_headQ_def]) >>
      `CL_Expr_WScoped 0 cv0.type` by metis_tac [] >>
      mp_tac (Q.SPECL [`(p:CL_BlockShape).nP`, `cv0.type`, `0`, `fvs`, `body`] CL_openPisAtFvars_WScoped) >>
      fs [CL_Cached_AllWS_def])
  >- metis_tac [CL_Verify_openPisAtFvars_length]
QED

(* Lean: ConLeche.Cached.holesOk_nestHoles  Verify_Cached_NestPosC.lean:687 *)
Theorem CL_Cached_holesOk_nestHoles:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    CL_NestCtxOk ctx ==>
    CL_Cached_AllWS ctx.nP ctx.params ==>
    CL_Cached_HolesOk (CL_NestCtx_hiAt ctx 0) holes
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  fs [CL_Cached_AllWS_def, CL_Cached_HolesOk_def] >>
  mp_tac (Q.SPEC `ctx` CL_nestHoles_ok) >> fs []
QED

(* Lean: ConLeche.Cached.nestCtx_params_eq  Verify_Cached_NestPosC.lean:691 *)
Theorem CL_Cached_nestCtx_params_eq:
  !(p:CL_BlockShape) (fvs:CL_Expr list) (findQ:CL_Name -> CL_ConstantInfo option).
    (CL_BlockShape_nestCtx p fvs findQ).params = fvs
Proof
  simp [CL_BlockShape_nestCtx_def]
QED

(* Lean: ConLeche.Cached.nestCtx_nP_eq  Verify_Cached_NestPosC.lean:694 *)
Theorem CL_Cached_nestCtx_nP_eq:
  !(p:CL_BlockShape) (fvs:CL_Expr list) (findQ:CL_Name -> CL_ConstantInfo option).
    (CL_BlockShape_nestCtx p fvs findQ).nP = p.nP
Proof
  simp [CL_BlockShape_nestCtx_def]
QED

(* Lean: ConLeche.Cached.allWS_hiAt  Verify_Cached_NestPosC.lean:697 *)
Theorem CL_Cached_allWS_hiAt:
  !(ctx:CL_NestCtx) (xs:CL_Expr list).
    CL_Cached_AllWS ctx.nP xs ==> CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) xs
Proof
  rpt strip_tac >> irule CL_Cached_AllWS_mono >>
  qexists_tac `(ctx:CL_NestCtx).nP` >> simp [CL_NestCtx_hiAt_def]
QED
