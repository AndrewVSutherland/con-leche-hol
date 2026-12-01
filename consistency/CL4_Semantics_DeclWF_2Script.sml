Theory CL4_Semantics_DeclWF_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3FEnvOk CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr
  CLT3_Kernel_FEnv CLT3_Kernel_Basis CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_Cached_StateC
  CLT3_Cached_ParsedC CLT3_Cached_Justify CLT3_Cached_Decls CLT_Verify_EnvWF CL3_Kernel_CheckDecl_1
  CL3_Cached_Decls_1 CL3_Cached_Decls_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_BridgeC_4
  CL3_Verify_CheckerF_1 CL3_Semantics_Bridge_Sound_1 CL3_Semantics_DeclWF_1 CL4_Kernel_CheckDecl_2
  CL4_Verify_Cached_JustifyBridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Continues the port of ConLeche/Semantics/DeclWF.lean after checker/CL3_Semantics_DeclWF_1
   (which ends with declRun_envWF, Lean line 284): the rest of the section "The step and the folds". *)

(* Lean: ConLeche.Semantics.checkDecl_envWF  Semantics_DeclWF.lean:296 *)
Theorem CL_Semantics_checkDecl_envWF:
  !(pins:CL_NatOpPinSet list) (FF:num) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration).
    CL_EnvWF env ==>
    CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins env d =
      CL_Except_ok env2 ==>
    CL_EnvWF env2
Proof
  metis_tac [CL_Semantics_declRun_envWF, CL_Semantics_checkDeclRun_ofEnvFactsK]
QED

(* Lean: ConLeche.Semantics.EnvWF.empty  Semantics_DeclWF.lean:301 *)
Theorem CL_Semantics_EnvWF_empty:
  CL_EnvWF CL_Env_empty
Proof
  simp [CL_EnvWF_def, CL_Env_empty_def]
QED

(* Lean: ConLeche.Semantics.foldlM_checkDecl_envWF  Semantics_DeclWF.lean:306 *)
Theorem CL_Semantics_foldlM_checkDecl_envWF:
  !(pins:CL_NatOpPinSet list) (FF:num) (ds:CL_Declaration list) (env:CL_Env) (env':CL_Env).
    CL_EnvWF env ==>
    CL_List_foldlM_exc
      (CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins) env ds =
      CL_Except_ok env' ==>
    CL_EnvWF env'
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_List_foldlM_exc_def, CL_Except_bind_ok] >>
  rpt strip_tac >> metis_tac [CL_Semantics_checkDecl_envWF]
QED

(* Lean: ConLeche.Semantics.checkDeclsPure_envWF  Semantics_DeclWF.lean:321 *)
Theorem CL_Semantics_checkDeclsPure_envWF:
  !(pins:CL_NatOpPinSet list) (FF:num) (ds:CL_Declaration list) (env':CL_Env).
    CL_checkDeclsPure_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins ds =
      CL_Except_ok env' ==>
    CL_EnvWF env'
Proof
  simp [CL_checkDeclsPure_CheckM_def] >>
  metis_tac [CL_Semantics_foldlM_checkDecl_envWF, CL_Semantics_EnvWF_empty]
QED

(* The erased FEnv proof fields survive a step of the fold (HOL only: the hypothesis `CL_FEnv_ok fe'` of
   CL_Cached_checkDeclStepC_run). *)
Theorem declStep_FEnv_ok[local]:
  !mode pins maxNatSize J p pd q.
    CL_Cached_declStep mode pins maxNatSize J p pd = CL_Except_ok q ==>
    CL_FEnv_ok (SND p) ==>
    CL_FEnv_ok (SND q)
Proof
  rpt strip_tac >>
  qspecl_then [`[pd]`, `mode`, `pins`, `maxNatSize`, `J`, `p`, `q`] mp_tac CL_Cached_foldlM_FEnv_ok >>
  simp [CL_List_foldlM_exc_def, CL_Except_bind_ok]
QED

(* Lean: ConLeche.Semantics.declsRun_envWF  Semantics_DeclWF.lean:327 *)
Theorem CL_Semantics_declsRun_envWF:
  !(pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun CL_CheckMode_verified pins maxNatSize J ds p q ==>
    SND p = CL_mkFEnv (SND p).env ==>
    CL_EnvWF (SND p).env ==>
    CL_EnvWF (SND q).env
Proof
  ntac 3 gen_tac >>
  ho_match_mp_tac CL_Cached_DeclsRun_ind >> simp [] >> rpt strip_tac >>
  drule declStep_FEnv_ok >> impl_tac >- metis_tac [CL_FEnv_ok_mkFEnv] >> disch_tac >>
  drule CL_Cached_declStep_ok >> strip_tac >> gvs [] >>
  qabbrev_tac `env = (SND p).env` >>
  sg `fe' = CL_mkFEnv fe'.env /\ CL_EnvWF fe'.env`
  >- (qpat_x_assum `CL_Cached_checkRecordC _ _ _ _ _ _ = _` mp_tac >>
      qpat_x_assum `SND p = _` (fn th => ONCE_REWRITE_TAC [th]) >>
      Cases_on `CL_Cached_justifiable pd`
      >- (Cases_on `J` >> simp [CL_Cached_checkRecordC_def] >> strip_tac >>
          drule_at (Pos last) CL_Cached_checkDeclStepC_run >> simp [CL_Cached_CSOKF_fresh] >>
          strip_tac >> metis_tac [CL_Semantics_checkDecl_envWF]) >>
      rename1 `CL_Cached_justifiable pd = SOME cv` >>
      Cases_on `J`
      >- (simp [CL_Cached_checkRecordC_def] >> strip_tac >>
          drule_at (Pos last) CL_Cached_checkDeclStepC_run >> simp [CL_Cached_CSOKF_fresh] >>
          strip_tac >> metis_tac [CL_Semantics_checkDecl_envWF]) >>
      (* the justification route: the statement's front door, pushed as an axiom *)
      strip_tac >>
      drule_at (Pos last) CL_Cached_checkRecordC_justified_run >> simp [CL_Cached_CSOKF_fresh] >>
      strip_tac >> simp [CL_mkFEnv_env] >>
      drule_all CL_Semantics_ConstantValRun_envWF_axiom >>
      `(<| name := cv.name ; levelParams := cv.levelParams ; type := cv.type |> : CL_ConstantVal) = cv` by
        simp [CL_ConstantVal_component_equality] >>
      simp []) >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.checkDecls_envWF  Semantics_DeclWF.lean:356 *)
Theorem CL_Semantics_checkDecls_envWF:
  !(pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (justify:CL_Env option) (env':CL_Env).
    CL_Cached_checkDeclsWith CL_CheckMode_verified pins maxNatSize ds justify = CL_Except_ok env' ==>
    CL_EnvWF env'
Proof
  rpt strip_tac >> drule CL_Cached_checkDecls_run >> strip_tac >>
  drule CL_Semantics_declsRun_envWF >> simp [CL_mkFEnv_env, CL_Semantics_EnvWF_empty]
QED
