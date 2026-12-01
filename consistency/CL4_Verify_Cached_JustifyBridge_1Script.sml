Theory CL4_Verify_Cached_JustifyBridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3FEnvOk CL_T3Triple CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr
  CLT3_Kernel_FEnv CLT3_Kernel_Basis CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_Cached_StateC
  CLT3_Cached_ParsedC CLT3_Cached_Justify CLT_Verify_EnvWF CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_BridgeC_1 CL3_Verify_BridgeDecl_1
  CL3_Semantics_Bridge_DeclRun_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Port of ConLeche/Verify/Cached/JustifyBridge.lean (one theorem; the file had no HOL counterpart). *)

(* Lean: ConLeche.Cached.checkRecordC_justified_run  Verify_Cached_JustifyBridge.lean:29 *)
Theorem CL_Cached_checkRecordC_justified_run:
  !(pins:CL_NatOpPinSet list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(J:CL_Cached_Solution) (pd:CL_Declaration) (cv:CL_ConstantVal).
       CL_Cached_justifiable pd = SOME cv ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOKF s0 ==>
          (!(fe':CL_FEnv) (s':CL_Cached_CState).
             CL_Cached_checkRecordC CL_CheckMode_verified pins (SOME J) (CL_mkFEnv env) pd s0 =
               CL_Except_ok (fe', s') ==>
             CL_Cached_CSOKF s' /\
             fe' = CL_mkFEnv <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |> /\
             CL_Cached_justifyWhy J (CL_mkFEnv env) cv = NONE /\
             CL_basisNamesOk pd /\
             (?(FF:num). CL_Semantics_ConstantValRun FF env cv cv.type))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Cached_checkRecordC _ _ _ _ _ _ = _` mp_tac >>
  simp [CL_Cached_checkRecordC_def, CL_StateT_bind_ok, CL_Cached_flushC_run] >>
  Cases_on `CL_Cached_justifyWhy J (CL_mkFEnv env) cv` >>
  simp [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  Cases_on `CL_basisNamesOk pd` >>
  simp [CL_StateT_bind_ok, CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  strip_tac >> gvs [] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env (CL_Cached_CState_flushed s0)` by
    simp [CL_Cached_flushC_csok] >>
  drule CL_Cached_checkConstantValC_spec >>
  disch_then (qspecl_then [`CL_Cached_CState_flushed s0`, `cv`, `F`, `F`, `F`] mp_tac) >>
  simp [CL_Triple_CheckCM_run, CL_Cached_Runs_def, CL_checkConstantVal_datF] >>
  strip_tac >> drule CL_Semantics_constantValRun_of >> strip_tac >>
  simp [CL_push_mkFEnv] >> metis_tac [CL_Cached_CSOK_residue]
QED
