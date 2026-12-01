Theory CL3_Verify_Cached_NestPosC_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Mono_3 indexedLists
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.nestFrame_eq *)
Theorem CL_Cached_nestFrame_eq_FueledM:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
       (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
          CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
       (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
          CL_nestFrame_FueledM ctx ops env rec prog hi us ds nPc grp st =
            CL_FueledM_bind
              (CL_familyKeyChecks_FueledM ops env ctx.findQ hi us ds
                 (MAP (\(x:CL_Name # CL_Expr). FST x) grp))
              (\(xr:unit).
                 let prog' = REVERSE
                         (MAPi
                            (\(x:num) (x1:CL_Name # CL_Expr).
                               let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                               (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
                            grp) ++
                         prog in
                 CL_FueledM_bind
                   (CL_nestGroupCtors_FueledM ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp))
                   (\(ctors:(CL_ConstantVal # num) list).
                      CL_FueledM_bind
                        (CL_nestCtors_FueledM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
                           (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                           (CL_Cached_frameHoles hi grp)
                           ctors
                           st)
                        (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
                           let (_, (st1:CL_NestState)) = xx in CL_FueledM_pure st1)))))
Proof
  simp [CL_nestFrame_FueledM_def, CL_Cached_frameHoles_def]
QED

(* FueledM's monotonicity side conditions are implicit in Lean. *)
Theorem frame_ops_ok[local]:
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!env d e t. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d e t)) /\
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)) /\
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e))
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >> rpt conj_tac >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono,
             CL_ensureSortCore_mono, CL_whnf_mono]
QED

Theorem frame_unwrap_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM x err)
Proof
  Cases_on `x` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

fun frame_mono ths =
  rpt (FIRST [(simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw,
                            frame_unwrap_ok, frame_ops_ok, ELIM_UNCURRY] >>
                       rpt (first_assum MATCH_ACCEPT_TAC ORELSE conj_tac) >> NO_TAC),
              irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac >> simp [ELIM_UNCURRY],
              FIRST (map irule ths),
              IF_CASES_TAC >> simp [ELIM_UNCURRY]]);

Theorem frame_whnfTel_ok[local]:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct >> rpt gen_tac >> simp [CL_whnfTelescope_FueledM_def] >>
  irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac >>
  simp [frame_ops_ok] >>
  BasicProvers.CASE_TAC >> frame_mono []
QED

Theorem frame_spine_ok[local]:
  !ds ty. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d ty ds)
Proof
  Induct >> rpt gen_tac >> simp [CL_checkSpineAt_FueledM_def, CL_FueledM_ok_pure] >>
  BasicProvers.CASE_TAC >> frame_mono []
QED

Theorem frame_family_ok[local]:
  !cs. CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct >> simp [CL_familyKeyChecks_FueledM_def, CL_FueledM_ok_pure] >>
  rpt strip_tac >> irule CL_FueledM_ok_bind >>
  simp [CL_familyKeyCheck_FueledM_def] >>
  BasicProvers.CASE_TAC >> simp [] >> TRY BasicProvers.CASE_TAC >>
  simp [CL_familyTelescope_FueledM_def, CL_reducedFormer_FueledM_def] >>
  frame_mono [frame_whnfTel_ok, frame_spine_ok]
QED

Theorem frame_group_ok[local]:
  !cs. CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  Induct >> simp [CL_nestGroupCtors_FueledM_def, ELIM_UNCURRY] >>
  rpt strip_tac >> frame_mono []
QED

Theorem frame_fields_ok[local]:
  (!ps d k e s. CL_FueledM_ok (rec ps d k e s)) ==>
  !n j e s. CL_FueledM_ok (CL_nestFields_FueledM rec prog base err n j e s)
Proof
  strip_tac >> Induct >> rpt gen_tac >>
  simp [CL_nestFields_FueledM_def, CL_FueledM_ok_pure] >>
  BasicProvers.CASE_TAC >> frame_mono []
QED

Theorem frame_ctors_ok[local]:
  (!x ps d k e s. CL_FueledM_ok (rec x ps d k e s)) ==>
  !cs st. CL_FueledM_ok
    (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes cs st)
Proof
  strip_tac >> Induct >> simp [CL_nestCtors_FueledM_def, CL_FueledM_ok_pure] >>
  gen_tac >> PairCases_on `h` >> simp [CL_nestCtors_FueledM_def, ELIM_UNCURRY] >>
  rpt gen_tac >> frame_mono [frame_fields_ok]
QED

fun frame_at_run th = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run, ETA_AX] th;

fun frame_run_bind witness =
  irule CL_Cached_Runs_bind >> rpt conj_tac >>
  TRY (rpt gen_tac >> simp [] >>
       frame_mono [frame_family_ok, frame_group_ok, frame_ctors_ok] >> NO_TAC) >>
  qexists_tac witness >> fs [CL_Cached_Runs_pure];

(* Lean: ConLeche.Cached.nestFrameS_spec  Verify_Cached_NestPosC.lean:407 *)
Theorem CL_Cached_nestFrameS_spec:
  !(env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       CL_Cached_RecSpec CL_CheckMode_verified env rec rec' ==>
       (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
          CL_Cached_AllWS hi ds ==>
          (!(grp:(CL_Name # CL_Expr) list) (st:CL_NestState) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Cached_ListAll (CL_Cached_GrpWS ds) grp ==>
             CL_Triple_CheckCM
               (CL_nestFrame_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env rec
                  prog
                  hi
                  us
                  ds
                  nPc
                  grp
                  st)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_NestState) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_nestFrame_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env rec' prog hi us ds
                       nPc
                       grp
                       st)
                    v))))
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_Triple_CheckCM_run, CL_Cached_nestFrame_eq_CheckCM,
        CL_Cached_nestFrame_eq_FueledM, frame_ops_ok, ELIM_UNCURRY, ETA_AX] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
  simp [CL_StateT_bind_ok, CL_StateT_pure_apply] >> disch_then strip_assume_tac >> gvs [] >>
  rename1 `CL_familyKeyChecks_CheckCM _ env _ hi us ds _ s0 = CL_Except_ok ((),s1)` >>
  rename1 `CL_nestGroupCtors ctx nPc _ s1 = CL_Except_ok (ctors,s2)` >>
  rename1 `CL_nestCtors_CheckCM _ _ _ _ _ _ _ _ _ _ ctors st s2 = CL_Except_ok (out,s3)` >>
  qmatch_asmsub_abbrev_tac `CL_nestCtors_CheckCM _ _ _ _ pp _ _ _ _ _ ctors st s2` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs (CL_familyKeyChecks_FueledM (CL_fueledOpsM CL_CheckMode_verified)
                     env ctx.findQ hi us ds (MAP FST grp)) ()` by
    (irule (frame_at_run CL_Cached_familyKeyChecksS_spec) >>
     fs [CL_NestCtxOk_def] >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `s0` >> simp []) >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s2 /\
   CL_Cached_Runs (CL_nestGroupCtors_FueledM ctx nPc (MAP FST grp)) ctors /\
   CL_Cached_ListAll CL_Cached_CtorClosed ctors` by
    (irule (frame_at_run CL_Cached_nestGroupCtorsS_spec) >>
     simp [] >> qexists_tac `s1` >> simp []) >>
  `CL_Cached_AllWS (hi + LENGTH grp) ds` by
    (irule CL_Cached_AllWS_mono >> qexists_tac `hi` >> simp []) >>
  `CL_Cached_AllWS (hi + LENGTH grp) (CL_Cached_frameHoles hi grp)` by
    (irule CL_Cached_frameHoles_wscoped >>
     fs [CL_Cached_GrpWS_def, CL_Cached_ListAll_def, CL_Cached_InstWS_def]) >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s3 /\
   CL_Cached_Runs (CL_nestCtors_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified)
                     env (\x:CL_Expr. rec') pp (hi + LENGTH grp) us ds (MAP FST grp)
                     (CL_Cached_frameHoles hi grp) ctors st) out /\
   CL_Cached_ListAll (CL_Cached_OutWS (hi + LENGTH grp)) (FST out)` by
    (irule (frame_at_run CL_Cached_nestCtorsS_spec) >>
     fs [CL_Cached_frameHoles_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`(\x:CL_Expr. rec)`, `s2`] >> simp []) >>
  fs [] >> frame_run_bind `()` >> frame_run_bind `ctors` >> frame_run_bind `out`
QED
