Theory CL3_Verify_Cached_GenRecC_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CheckerC CLT3_Cached_IndRec
  CLT3_Cached_IotaReadC CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs CLT3_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_NatOpPinSet CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_EnvWF
  CLT_Verify_Inductives_NestedRead CLT_Verify_Shift CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL3_Kernel_CheckDecl_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_ClassRead_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2
  CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5
  CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_StreamRecsInv_1
  CL3_Verify_Inductives_StreamRecsInv_2 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2 CL3_Verify_Inductives_TargetAuxFire_3
  CL3_Verify_Inductives_TargetAuxFire_4 CL3_Verify_Inductives_TargetAuxFire_5
  CL3_Verify_Inductives_TargetAuxFire_6 CL3_Cached_CheckerC_1 CL3_Kernel_DeclCheck_1
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
  CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21
  CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23 CL3_Verify_Cached_NestPosC_24
  CL3_Verify_Cached_NestPosC_25 CL3_Verify_Cached_NestPosC_26 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem class_key_run_local:
  LENGTH params = nP /\ CL_Cached_AllWS nP params /\
  CL_classKeyOf_CheckCM nP params k s = CL_Except_ok (b,t) ==>
  t = s /\ CL_Cached_KeyWS nP b /\
  (!ff. CL_classKeyOf_FueledM nP params k ff = CL_Except_ok b)
Proof
  simp [CL_classKeyOf_CheckCM_def, CL_classKeyOf_FueledM_def] >>
  IF_CASES_TAC >>
  simp [CL_StateT_pure_apply, CL_StateT_bind_ok, CL_StateT_throw_apply,
        CL_FueledM_pure_def] >>
  strip_tac >> gvs [] >> metis_tac [CL_Cached_classKeyOf_ws]
QED

Theorem class_keys_loop_run_local:
  !nP params. LENGTH params = nP /\ CL_Cached_AllWS nP params ==>
  !l bs s v t.
    CL_Cached_ListAll (CL_Cached_KeyWS nP) bs /\
    CL_List_mapMLoop_st (CL_classKeyOf_CheckCM nP params) l bs s =
      CL_Except_ok (v,t) ==>
    t = s /\ CL_Cached_ListAll (CL_Cached_KeyWS nP) v /\
    (!ff. CL_List_mapMLoop_FueledM (CL_classKeyOf_FueledM nP params) l bs ff =
      CL_Except_ok v)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `l`
  >- simp [CL_List_mapMLoop_st_def, CL_List_mapMLoop_FueledM_def,
           CL_StateT_pure_apply, CL_FueledM_pure_def, CL_Cached_ListAll_def] >>
  simp [CL_List_mapMLoop_st_def, CL_StateT_bind_ok] >> rpt gen_tac >> strip_tac >>
  rename1 `CL_classKeyOf_CheckCM nP params k s = CL_Except_ok (b,u)` >>
  drule_all class_key_run_local >> strip_tac >>
  qpat_x_assum `u = s` SUBST_ALL_TAC >>
  `CL_Cached_ListAll (CL_Cached_KeyWS nP) (b::bs)` by
    (rw [CL_Cached_ListAll_def] >> metis_tac [CL_Cached_ListAll_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs [CL_List_mapMLoop_FueledM_def, CL_FueledM_bind_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.classKeysLoopS_spec  Verify_Cached_GenRecC.lean:333 *)
Theorem CL_Cached_classKeysLoopS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (params:CL_Expr list).
    LENGTH params = nP ==>
    CL_Cached_AllWS nP params ==>
    (!(l:CL_ClassKey list) (bs:CL_ClassKey list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode F env s0 ==>
       CL_Cached_ListAll (CL_Cached_KeyWS nP) bs ==>
       CL_Triple_CheckCM (CL_List_mapMLoop_st (CL_classKeyOf_CheckCM nP params) l bs)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ClassKey list) (s':CL_Cached_CState).
            CL_Cached_CSOK mode F env s' /\
            CL_Cached_Runs (CL_List_mapMLoop_FueledM (CL_classKeyOf_FueledM nP params) l bs) v /\
            CL_Cached_ListAll (CL_Cached_KeyWS nP) v))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_run] >> BETA_TAC >>
  map_every qx_gen_tac [`mode`,`env`,`nP`,`params`] >> disch_tac >> disch_tac >>
  map_every qx_gen_tac [`l`,`bs`,`s0`] >> disch_tac >> disch_tac >>
  map_every qx_gen_tac [`v`,`t`] >> disch_tac >>
  qspecl_then [`nP`,`params`] mp_tac class_keys_loop_run_local >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`l`,`bs`,`s0`,`v`,`t`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  gvs [CL_Cached_Runs_def] >> qexists_tac `0` >> simp []
QED

(* Aux: checkBlockClasses at FueledM (the instance the statement below runs; copy of the Lean body with FueledM's bind/pure/throw) *)
Definition CL_checkBlockClasses_FueledM_def:
  (CL_checkBlockClasses_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> num -> (CL_CheckError, CL_ClassRead # CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe1:CL_FEnv)
    (p:CL_BlockShape)
    (params:CL_Expr list) =
    CL_FueledM_bind (CL_unwrapOr_FueledM (CL_classRead p.nP (CL_classNPcOf p fe1) p.recs)
         (CL_CheckError_invalid
            (CL_Str
               "generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"))) (\(rd:CL_ClassRead).
    CL_FueledM_bind (CL_List_mapM_FueledM (CL_classKeyOf_FueledM p.nP params) (CL_ClassRead_classes rd)) (\(keys:CL_ClassKey list).
    CL_FueledM_bind (CL_classMajors_FueledM ops fe1 p params keys) (\(Ms:CL_TargetMajor list).
    let xdo_jp = (\(xr:unit). CL_FueledM_pure (rd, Ms)) in
    if EVERY (\(t:num). LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
         (COUNT_LIST (CL_BlockShape_k p)) then
      xdo_jp ()
    else
      CL_FueledM_bind (CL_FueledM_throw
           (CL_CheckError_invalid
              (CL_Str
                 "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"))) (\(xr:unit).
      xdo_jp xr))))
End

Theorem mapM_st_loop_local:
  !l bs. CL_List_mapMLoop_st f l bs =
    CL_StateT_bind (CL_List_mapM_st f l)
      (\xs. CL_StateT_pure (REVERSE bs ++ xs))
Proof
  Induct_on `l`
  >- simp [CL_List_mapMLoop_st_def, CL_List_mapM_st_def, CL_StateT_bind_pure] >>
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_List_mapMLoop_st_def, CL_List_mapM_st_def] >>
  PURE_ASM_REWRITE_TAC [] >>
  ONCE_REWRITE_TAC [CL_StateT_bind_assoc] >> BETA_TAC >>
  ONCE_REWRITE_TAC [CL_StateT_bind_assoc] >> BETA_TAC >>
  PURE_REWRITE_TAC [CL_StateT_bind_pure, REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >> BETA_TAC >> REFL_TAC
QED

Theorem mapM_st_eq_loop_local:
  CL_List_mapM_st f l = CL_List_mapMLoop_st f l []
Proof
  simp [mapM_st_loop_local, FUN_EQ_THM, CL_StateT_bind_apply] >>
  qx_gen_tac `s` >> namedCases_on `CL_List_mapM_st f l s` ["err", "p"] >>
  simp [CL_StateT_pure_apply] >> PairCases_on `p` >> simp [CL_StateT_pure_apply]
QED

Theorem class_keys_map_run_local:
  LENGTH params = nP /\ CL_Cached_AllWS nP params /\
  CL_List_mapM_st (CL_classKeyOf_CheckCM nP params) l s = CL_Except_ok (v,t) ==>
  t = s /\ CL_Cached_ListAll (CL_Cached_KeyWS nP) v /\
  (!ff. CL_List_mapM_FueledM (CL_classKeyOf_FueledM nP params) l ff =
    CL_Except_ok v)
Proof
  simp [mapM_st_eq_loop_local, CL_List_mapM_FueledM_def] >> strip_tac >>
  `CL_Cached_ListAll (CL_Cached_KeyWS nP) []` by simp [CL_Cached_ListAll_def] >>
  qspecl_then [`nP`,`params`] mp_tac class_keys_loop_run_local >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`l`,`[]`,`s`,`v`,`t`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.checkBlockClassesS_spec  Verify_Cached_GenRecC.lean:352 *)
Theorem CL_Cached_checkBlockClassesS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (params:CL_Expr list).
       LENGTH params = p.nP ==>
       CL_Cached_AllWS p.nP params ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkBlockClasses_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env)
               p
               params)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:CL_ClassRead # CL_TargetMajor list) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkBlockClasses_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) p
                    params)
                 v /\
               CL_Cached_ListAll (CL_Cached_ClassMajScoped p.nP) (SND v))))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_run] >> BETA_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  gvs [CL_checkBlockClasses_CheckCM_def, Once CL_StateT_bind_ok] >>
  Cases_on `CL_classRead p.nP (CL_classNPcOf p (CL_mkFEnv env)) p.recs` >>
  gvs [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  gvs [CL_StateT_bind_ok, CL_StateT_if_apply, CL_StateT_bind_throw,
       CL_StateT_pure_apply, CL_StateT_throw_apply, AllCaseEqs()] >>
  drule_all class_keys_map_run_local >> strip_tac >> gvs [] >>
  drule_all (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_classMajorsS_spec) >>
  strip_tac >> gvs [CL_Cached_Runs_def] >>
  qexists_tac `FF` >>
  simp [CL_checkBlockClasses_FueledM_def, CL_unwrapOr_FueledM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED
