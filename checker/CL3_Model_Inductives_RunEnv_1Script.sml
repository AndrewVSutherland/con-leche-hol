Theory CL3_Model_Inductives_RunEnv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Mono_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_BridgeCS4_1
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_1 CL3_Verify_EnvExt_2 CL3_Verify_EnvExt_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem runEnv_whnfTelescope_ok[local]:
  !n ops env i e.
    (!d a. CL_FueledM_ok ((ops:CL_CheckerOps_FueledM).whnf env d a)) ==>
    CL_FueledM_ok (CL_whnfTelescope_FueledM ops env i n e)
Proof
  Induct_on `n` >> rpt strip_tac >>
  simp [CL_whnfTelescope_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  Cases_on `a` >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >>
  simp [FORALL_PROD, CL_FueledM_ok_pure] >>
  first_x_assum irule >> simp []
QED

Theorem runEnv_reducedFormer_ok[local]:
  !mode env cv n.
    CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof
  rpt gen_tac >> simp [CL_reducedFormer_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [FORALL_PROD, CL_FueledM_ok_pure] >>
  irule runEnv_whnfTelescope_ok >>
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem runEnv_reducedFormer_up[local]:
  !mode env cv n f g r.
    f <= g ==>
    CL_reducedFormer_CheckM (CL_fueledOps mode f) env cv n = CL_Except_ok r ==>
    CL_reducedFormer_CheckM (CL_fueledOps mode g) env cv n = CL_Except_ok r
Proof
  simp [GSYM CL_reducedFormer_datF] >>
  metis_tac [runEnv_reducedFormer_ok, CL_FueledM_ok_def]
QED

(* Lean: ConLeche.Model.familyTelescope_unique  Model_Inductives_RunEnv.lean:32 *)
Theorem CL_Model_familyTelescope_unique:
  !(env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (F1:num) (F2:num) (t1:CL_Expr) (t2:CL_Expr).
    CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified F1) env cv caps = CL_Except_ok t1 ==>
    CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified F2) env cv caps = CL_Except_ok t2 ==>
    t1 = t2
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  qpat_x_assum `CL_familyTelescope_CheckM (CL_fueledOps _ F1) _ _ _ = _`
    (strip_assume_tac o MATCH_MP CL_familyTelescope_cases) >>
  qpat_x_assum `CL_familyTelescope_CheckM (CL_fueledOps _ F2) _ _ _ = _`
    (strip_assume_tac o MATCH_MP CL_familyTelescope_cases) >>
  gvs [] >>
  qspecl_then [`CL_CheckMode_verified`, `env`, `cv`, `caps.nparams + caps.nIdx`,
               `F1`, `MAX F1 F2`, `cvR`] mp_tac runEnv_reducedFormer_up >>
  qspecl_then [`CL_CheckMode_verified`, `env`, `cv`, `caps.nparams + caps.nIdx`,
               `F2`, `MAX F1 F2`, `cvR'`] mp_tac runEnv_reducedFormer_up >>
  simp [MAX_LE] >> rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Model.readTelescope  Model_Inductives_RunEnv.lean:55 *)
Definition CL_Model_readTelescope_def:
  (CL_Model_readTelescope : CL_Env -> CL_ConstantVal -> CL_IndCaps -> CL_Expr) (env:CL_Env)
    (cv:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if ?(FF:num) (ty:CL_Expr).
         CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok ty then
      @(ty:CL_Expr).
        CL_familyTelescope_CheckM
          (CL_fueledOps CL_CheckMode_verified
             (@(FF:num).
                ?(ty1:CL_Expr).
                  CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps =
                    CL_Except_ok ty1))
          env
          cv
          caps =
          CL_Except_ok ty
    else
      cv.type
End

(* Lean: ConLeche.Model.readTelescope_eq  Model_Inductives_RunEnv.lean:61 *)
Theorem CL_Model_readTelescope_eq:
  !(env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (FF:num) (ty:CL_Expr).
    CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok ty ==>
    CL_Model_readTelescope env cv caps = ty
Proof
  rpt gen_tac >> disch_tac >>
  SUBGOAL_THEN
    ``?f t. CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified f) env cv caps = CL_Except_ok t``
    (fn h => simp [CL_Model_readTelescope_def, h] >>
             assume_tac (SELECT_RULE (SELECT_RULE h)) >>
             metis_tac [CL_Model_familyTelescope_unique]) >>
  qexistsl_tac [`FF`, `ty`] >> simp []
QED

Theorem runEnv_find_append_isSome[local]:
  !xs ys P. IS_SOME (FIND P ys) ==> IS_SOME (FIND P (xs ++ ys))
Proof
  Induct >> simp [FIND_thm] >> rw []
QED

(* Lean: ConLeche.Model.findTable_of_added  Model_Inductives_RunEnv.lean:70 *)
Theorem CL_Model_findTable_of_added:
  !(env:CL_Env) (env2:CL_Env) (new:CL_ConstantInfo list).
    env2.consts = new ++ env.consts ==>
    env2.tables = env.tables ==>
    (!(TT:CL_Name). IS_SOME (CL_Env_findQ env TT) ==> CL_Env_findTableQ env2 TT = CL_Env_findTableQ env TT)
Proof
  rpt strip_tac >>
  `IS_SOME (CL_Env_findQ env2 TT)` by (
    fs [CL_Env_findQ_def] >> irule runEnv_find_append_isSome >> simp []) >>
  simp [CL_Env_findTableQ_def]
QED

(* Lean: ConLeche.Model.familyTelescope_ext  Model_Inductives_RunEnv.lean:81 *)
Theorem CL_Model_familyTelescope_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(FF:num) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Expr_constsResolve env1 cv.type ==>
       CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env2 cv caps =
         CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env1 cv caps)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `CL_Verify_Res env1 cv.type` by simp [CL_Verify_Res_def] >>
  drule CL_Verify_whnfTelescope_ext >>
  disch_then (qspecl_then [`FF`, `caps.nparams + caps.nIdx`, `0`, `cv.type`] mp_tac) >>
  simp [CL_familyTelescope_CheckM_def, CL_reducedFormer_CheckM_def]
QED

(* Lean: ConLeche.Model.NatFacts  Model_Inductives_RunEnv.lean:89 *)
Definition CL_Model_NatFacts_def:
  CL_Model_NatFacts (env:CL_Env) <=>
    IS_SOME (CL_Env_findQ env CL_natName) \/
    IS_SOME (CL_Env_findQ env CL_natZeroName) \/
    IS_SOME (CL_Env_findQ env CL_natSuccName) ==>
    IS_SOME (CL_Env_findQ env CL_natName) /\
    IS_SOME (CL_Env_findQ env CL_natZeroName) /\
    IS_SOME (CL_Env_findQ env CL_natSuccName)
End
