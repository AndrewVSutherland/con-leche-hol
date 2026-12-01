Theory CL3_Verify_Cached_TargetRecC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Level CLT3_Cached_CheckerC CLT_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT3_Cached_StateC CLT3_Kernel_ExprOps CL_Kernel_Expr_2
  CLT_Verify_Shift CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape CL_Verify_Shift_1
  CLT3_Kernel_Inductives_Positivity CL_Kernel_Name_1 CLT_Kernel_Basis_Names CLT3_Kernel_Core CL_Kernel_Expr_1
  CLT_Verify_Inductives_NestedRead CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_SimCS_1 CL3_Verify_Inductives_RecCheckScope_1
  CL3_Verify_Inductives_RecCheckScope_2 CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2
  CL3_Verify_Cached_BlockRunC_3 CL3_Verify_Cached_BlockRunC_4 CL3_Verify_Cached_BlockRunC_5
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
  CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21
  CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23 CL3_Verify_Cached_NestPosC_24
  CL3_Verify_Cached_NestPosC_25 CL3_Verify_Cached_NestPosC_26 CL3_Verify_EnvBound_1
  CL3_Verify_Mono_3 CL3_Verify_CheckerF_1
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem target_runs_bind:
  CL_FueledM_ok x /\ CL_Cached_Runs x a /\ CL_FueledM_ok (k a) /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  rw [CL_FueledM_ok_def, CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  `FF <= MAX FF FF' /\ FF' <= MAX FF FF'` by simp [MAX_LE] >>
  metis_tac []
QED

Theorem target_runs_bind_at:
  (?a. CL_FueledM_ok x /\ CL_Cached_Runs x a /\
       CL_FueledM_ok (k a) /\ CL_Cached_Runs (k a) b) ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  metis_tac [target_runs_bind]
QED

Theorem target_exists_false:
  EVERY ($~ o P) xs ==> (EXISTS P xs <=> F)
Proof
  REWRITE_TAC [GSYM listTheory.NOT_EXISTS]
QED

fun target_from_spec th qs =
  ASSUM_LIST (fn hs =>
    let fun loop th args =
      if boolSyntax.is_imp (concl th) then
        let val (ante, _) = boolSyntax.dest_imp (concl th)
            val h = case List.find (fn h => aconv (concl h) ante) hs of
                      SOME h => h
                    | NONE => EQT_ELIM (SIMP_CONV (srw_ss()) hs ante)
        in loop (MP th h) args end
      else case args of [] => th | q::rest => loop (Q.SPEC q th) rest
    in strip_assume_tac (loop (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] th) qs) end);

(* Lean: ConLeche.Cached.targetOutsideInstS_spec  Verify_Cached_TargetRecC.lean:82 *)
Theorem CL_Cached_targetOutsideInstS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_targetOutsideInst_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            II
            us
            ds)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:num # CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_targetOutsideInst_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) II us ds)
              v))
Proof
  simp [CL_Triple_CheckCM_run, CL_targetOutsideInst_CheckCM_def, CL_targetOutsideInst_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_FEnv_findQ (CL_mkFEnv env) II` >> gvs [CL_StateT_throw_apply] >>
  Cases_on `x` >> gvs [CL_StateT_throw_apply, CL_StateT_bind_ok] >>
  rename1 `CL_FEnv_findQ (CL_mkFEnv env) II = SOME (CL_ConstantInfo_indInfo cv caps)` >>
  rename1 `CL_familyTelescope_CheckCM _ _ cv caps s0 = CL_Except_ok (tyI,s1)` >>
  `~CL_Expr_hasFvar (cv:CL_ConstantVal).type` by metis_tac [CL_Cached_find_closed] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs (CL_familyTelescope_FueledM (CL_fueledOpsM CL_CheckMode_verified)
                      (CL_mkFEnv env).env cv caps) tyI`
    by metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_familyTelescopeF_spec] >>
  Cases_on `CL_instPisWith ds (CL_Expr_instantiateLevelParams (cv:CL_ConstantVal).levelParams us tyI)` >>
  gvs [CL_StateT_throw_apply] >>
  Cases_on `CL_Expr_piBinders x` >> gvs [] >>
  rename1 `CL_Expr_piBinders x = (ibs, tailTy)` >>
  Cases_on `tailTy` >> gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  fs [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def] >>
  qexists_tac `FF` >> simp [CL_Except_bind_simps]
QED

Theorem target_ops_mono:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d a) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d a)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono, CL_whnf_mono]
QED

Theorem target_if_mono:
  CL_FueledM_ok x /\ CL_FueledM_ok y ==> CL_FueledM_ok (if b then x else y)
Proof
  Cases_on `b` >> simp []
QED

fun target_mono extra =
  rpt (FIRST [simp (target_ops_mono :: CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: extra) >> NO_TAC,
              CHANGED_TAC BETA_TAC, irule CL_FueledM_ok_bind, irule target_if_mono, conj_tac, gen_tac]);

Theorem target_params_mono:
  !ass bs. CL_FueledM_ok (CL_targetParamsDefEq_FueledM (CL_fueledOpsM mode) env d absM pfvs ass bs)
Proof
  Induct >> gen_tac >> Cases_on `bs` >> simp [CL_targetParamsDefEq_FueledM_def] >> target_mono []
QED

(* Lean: ConLeche.Cached.targetParamsDefEqS_spec  Verify_Cached_TargetRecC.lean:93 *)
Theorem CL_Cached_targetParamsDefEqS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (absM:CL_Expr -> CL_Expr).
       (!(e:CL_Expr). CL_Expr_WScoped d e ==> CL_Expr_WScoped d (absM e)) ==>
       (!(pfvs:CL_Expr list).
          (!(x:CL_Expr). MEM x pfvs ==> CL_Expr_WScoped d x) ==>
          (!(ass:CL_Expr list) (bs:CL_Expr list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_targetParamsDefEq_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  d
                  absM
                  pfvs
                  ass
                  bs)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:bool) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_targetParamsDefEq_FueledM (CL_fueledOpsM CL_CheckMode_verified) env d absM pfvs ass
                       bs)
                    v))))
Proof
  simp [CL_Triple_CheckCM_run] >> gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  Induct >> gen_tac >> Cases_on `bs` >>
  simp [CL_targetParamsDefEq_CheckCM_def, CL_targetParamsDefEq_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt (gen_tac ORELSE disch_tac) >> gvs [] >>
  Cases_on `((CL_Expr_bvarB h = 0 /\ CL_Expr_bvarB h' = 0) /\ CL_Expr_fvarB h <= LENGTH pfvs) /\
            CL_Expr_fvarB h' <= LENGTH pfvs` >>
  fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `absM (CL_targetCanonParams pfvs h) = absM (CL_targetCanonParams pfvs h')` >> fs []
  >- metis_tac [] >>
  `CL_Expr_WScoped d (absM (CL_targetCanonParams pfvs h)) /\
   CL_Expr_WScoped d (absM (CL_targetCanonParams pfvs h'))`
    by metis_tac [CL_targetCanonParams_WScoped, CL_Expr_fvarB_le] >>
  fs [CL_StateT_bind_ok] >>
  target_from_spec CL_Cached_inferS_spec
    [`env`, `d`, `absM (CL_targetCanonParams pfvs h)`, `s0`, `xx`, `s1`] >>
  target_from_spec CL_Cached_inferS_spec
    [`env`, `d`, `absM (CL_targetCanonParams pfvs h')`, `s1`, `xx1`, `s1'`] >>
  target_from_spec CL_Cached_defeqS_spec
    [`env`, `d`, `absM (CL_targetCanonParams pfvs h)`, `absM (CL_targetCanonParams pfvs h')`,
     `s1'`, `r`, `s1''`] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs (if r then CL_targetParamsDefEq_FueledM (CL_fueledOpsM CL_CheckMode_verified) env d absM pfvs ass t
                  else CL_FueledM_pure F) v`
    by (Cases_on `r` >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >> metis_tac []) >>
  simp [] >>
  irule target_runs_bind_at >> qexists_tac `xx` >> simp [target_ops_mono] >>
  conj_tac >- target_mono [target_params_mono] >>
  irule target_runs_bind_at >> qexists_tac `xx1` >> simp [target_ops_mono] >>
  conj_tac >- target_mono [target_params_mono] >>
  irule target_runs_bind_at >> qexists_tac `r` >> simp [target_ops_mono] >>
  target_mono [target_params_mono]
QED

(* Lean: ConLeche.Cached.targetClassMatchS_spec  Verify_Cached_TargetRecC.lean:130 *)
Theorem CL_Cached_targetClassMatchS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       (!(t:CL_Expr). MEM t formerTys ==> CL_Expr_WScoped 0 t) ==>
       (!(pfvs:CL_Expr list) (ds:CL_Expr list) (eds:CL_Expr list) (us:CL_Level list) (lvls:CL_Level list).
          (!(x:CL_Expr). MEM x pfvs ==> CL_Expr_WScoped (LENGTH pfvs) x) ==>
          (!(s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_targetClassMatch_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  p
                  formerTys
                  pfvs
                  us
                  ds
                  lvls
                  eds)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:bool) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_targetClassMatch_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys pfvs
                       us
                       ds
                       lvls
                       eds)
                    v))))
Proof
  simp [CL_Triple_CheckCM_run, CL_targetClassMatch_CheckCM_def, CL_targetClassMatch_FueledM_def] >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  Cases_on `CL_Level_isEquivList us lvls = SOME T` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  `!x. MEM x pfvs ==> CL_Expr_WScoped (LENGTH pfvs + LENGTH formerTys) x`
    by (rpt strip_tac >> irule CL_Expr_WScoped_mono >> qexists_tac `LENGTH pfvs` >> simp []) >>
  `!e. CL_Expr_WScoped (LENGTH pfvs + LENGTH formerTys) e ==>
       CL_Expr_WScoped (LENGTH pfvs + LENGTH formerTys)
         (CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
           (CL_targetHoles formerTys (LENGTH pfvs)) e)`
    by metis_tac [CL_targetAbs_WScoped, CL_Cached_targetHoles_WScoped] >>
  fs [AC ADD_ASSOC ADD_COMM] >>
  target_from_spec CL_Cached_targetParamsDefEqS_spec
    [`env`, `LENGTH (formerTys:CL_Expr list) + LENGTH (pfvs:CL_Expr list)`,
     `CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
       (CL_targetHoles formerTys (LENGTH (pfvs:CL_Expr list)))`, `pfvs`, `ds`, `eds`, `s0`, `v`, `s'`] >> simp []
QED

Theorem target_class_mono:
  CL_FueledM_ok (CL_targetClassMatch_FueledM (CL_fueledOpsM mode) env p formerTys pfvs us ds lvls eds)
Proof
  simp [CL_targetClassMatch_FueledM_def] >> target_mono [target_params_mono]
QED

Theorem target_nfs_mono:
  !es. CL_FueledM_ok (CL_targetMajorNfs_FueledM (CL_fueledOpsM mode) env p formerTys pfvs us ds ctors es)
Proof
  Induct >> simp [CL_targetMajorNfs_FueledM_def] >> target_mono [target_class_mono]
QED

(* Lean: ConLeche.Cached.targetMajorNfsS_spec  Verify_Cached_TargetRecC.lean:145 *)
Theorem CL_Cached_targetMajorNfsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       (!(t:CL_Expr). MEM t formerTys ==> CL_Expr_WScoped 0 t) ==>
       (!(pfvs:CL_Expr list) (ds:CL_Expr list) (us:CL_Level list) (ctors:(CL_ConstantVal # num) list).
          (!(x:CL_Expr). MEM x pfvs ==> CL_Expr_WScoped (LENGTH pfvs) x) ==>
          (!(es:CL_NestCtorNf list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_targetMajorNfs_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p
                  formerTys
                  pfvs
                  us
                  ds
                  ctors
                  es)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_NestCtorNf list) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_targetMajorNfs_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys pfvs us
                       ds
                       ctors
                       es)
                    v))))
Proof
  simp [CL_Triple_CheckCM_run] >> gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct >> simp [CL_targetMajorNfs_CheckCM_def, CL_targetMajorNfs_FueledM_def,
                  CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_tac) >> gvs [] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs (CL_targetMajorNfs_FueledM (CL_fueledOpsM CL_CheckMode_verified)
                    env p formerTys pfvs us ds ctors es) rest` by metis_tac [] >>
  Cases_on `EXISTS (\x. (FST x).name = h.ctor) ctors` >>
  fs [target_exists_false, CL_StateT_bind_ok, CL_StateT_pure_apply] >> gvs [] >>
  TRY (irule target_runs_bind_at >>
       simp [target_nfs_mono, CL_FueledM_ok_pure, CL_Cached_Runs_pure_eq] >> NO_TAC) >>
  rename1 `CL_targetClassMatch_CheckCM _ env p formerTys pfvs us ds _ _ s1 = CL_Except_ok (r,sm)` >>
  target_from_spec CL_Cached_targetClassMatchS_spec
    [`env`, `p`, `formerTys`, `pfvs`, `ds`, `(h:CL_NestCtorNf).ds`, `us`, `(h:CL_NestCtorNf).lvls`, `s1`, `r`, `sm`] >>
  `s' = sm /\ v = (if r then h::rest else rest)`
    by (Cases_on `r` >> gvs [CL_StateT_pure_apply]) >>
  gvs [] >> irule target_runs_bind_at >> qexists_tac `rest` >> simp [target_nfs_mono] >>
  conj_tac >- target_mono [target_class_mono] >>
  irule target_runs_bind_at >> qexists_tac `r` >>
  simp [target_class_mono, COND_RAND, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED

(* Lean: ConLeche.Cached.targetMajorOfS_spec  Verify_Cached_TargetRecC.lean:164 *)
Theorem CL_Cached_targetMajorOfS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_targetMajorOf_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            p
            pfvs
            fvs
            mty)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_TargetMajor) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_targetMajorOf_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) p pfvs fvs mty)
              v))
Proof
  simp [CL_Triple_CheckCM_run, CL_targetMajorOf_CheckCM_def, CL_targetMajorOf_FueledM_def,
        CL_StateT_bind_throw] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_Expr_getAppFn mty` >> gvs [CL_StateT_throw_apply] >>
  rename1 `CL_Expr_getAppFn mty = CL_Expr_const II us` >>
  Cases_on `CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p)`
  >- (Cases_on `II = CL_quotName` >> gvs [CL_StateT_throw_apply] >>
      Cases_on `CL_targetCtorsOf (CL_mkFEnv env) II` >> gvs [CL_StateT_throw_apply] >>
      rename1 `CL_targetCtorsOf (CL_mkFEnv env) II = SOME nc` >>
      PairCases_on `nc` >> gvs [] >>
      Cases_on `LENGTH (TAKE nc0 (CL_Expr_getAppArgs mty)) = nc0 /\
                EVERY (\x. CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP)
                  (TAKE nc0 (CL_Expr_getAppArgs mty))` >> gvs [CL_StateT_throw_apply] >>
      Cases_on `EXISTS (\x. CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 x)
                  (TAKE nc0 (CL_Expr_getAppArgs mty))` >>
      gvs [target_exists_false, CL_StateT_throw_apply] >>
      fs [CL_StateT_bind_ok] >>
      rename1 `CL_targetOutsideInst_CheckCM _ _ II us _ s0 = CL_Except_ok (inst,sinst)` >>
      PairCases_on `inst` >> gvs [] >>
      target_from_spec CL_Cached_targetOutsideInstS_spec
        [`env`, `II`, `us`, `TAKE nc0 (CL_Expr_getAppArgs mty)`, `s0`, `(inst0,inst1)`, `sinst`] >>
      Cases_on `CL_Level_isEquiv inst1 p.resSort` >>
      gvs [CL_liftFueled_def, CL_StateT_throw_apply, CL_StateT_pure_apply,
           CL_liftFueled_FueledM_def, CL_StateT_bind_throw, CL_StateT_bind_pure] >>
      rename1 `CL_Level_isEquiv inst1 p.resSort = SOME agree` >>
      Cases_on `agree` >> gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
      fs [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def] >>
      qexists_tac `FF` >> simp [CL_Except_bind_simps, CL_liftFueled_FueledM_def, CL_FueledM_pure_def]) >>
  gvs [] >> rename1 `CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p) = SOME idx` >>
  Cases_on `oEL idx p.members` >>
  gvs [CL_StateT_bind_ok, CL_unwrapOr_def, CL_unwrapOr_FueledM_def, CL_StateT_throw_apply,
       CL_StateT_pure_apply] >>
  Cases_on `us = MAP CL_Level_param (CL_BlockShape_lps p) /\
            TAKE p.nP (CL_Expr_getAppArgs mty) = TAKE p.nP fvs` >>
  gvs [CL_StateT_throw_apply, CL_StateT_pure_apply, CL_Cached_Runs_def,
       CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

Theorem target_pin_mono:
  !xs. CL_FueledM_ok (CL_targetPinTys_FueledM (CL_fueledOpsM mode) env d xs)
Proof
  Induct >> simp [CL_targetPinTys_FueledM_def] >> target_mono []
QED

(* Lean: ConLeche.Cached.targetPinTysS_spec  Verify_Cached_TargetRecC.lean:174 *)
Theorem CL_Cached_targetPinTysS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (xs:CL_Expr list).
       CL_Cached_AllWS d xs ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_targetPinTys_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env d xs)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs (CL_targetPinTys_FueledM (CL_fueledOpsM CL_CheckMode_verified) env d xs) v)))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt gen_tac >> strip_tac >> gen_tac >>
  Induct >>
  simp [CL_Cached_AllWS_cons_eq, CL_targetPinTys_CheckCM_def, CL_targetPinTys_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_tac) >> gvs [] >>
  target_from_spec CL_Cached_inferS_spec [`env`, `d`, `h`, `s0`, `xx`, `s1`] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs (CL_targetPinTys_FueledM (CL_fueledOpsM CL_CheckMode_verified) env d xs) ()`
    by metis_tac [] >>
  simp [] >> irule target_runs_bind_at >> qexists_tac `xx` >>
  simp [target_ops_mono, target_pin_mono]
QED

Theorem target_whnf_telescope_mono:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct >> simp [CL_whnfTelescope_FueledM_def] >> rpt gen_tac >>
  irule CL_FueledM_ok_bind >> simp [target_ops_mono] >> gen_tac >>
  Cases_on `a` >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  PairCases_on `a` >> simp [CL_FueledM_ok_pure]
QED

Theorem target_family_telescope_mono:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  simp [CL_familyTelescope_FueledM_def, CL_reducedFormer_FueledM_def] >>
  target_mono [target_whnf_telescope_mono] >>
  Cases_on `a` >> simp [CL_FueledM_ok_pure]
QED

Theorem target_spine_mono:
  !ds ty. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d ty ds)
Proof
  Induct >> gen_tac >> Cases_on `ty` >> simp [CL_checkSpineAt_FueledM_def] >> target_mono []
QED

Theorem target_family_key_mono:
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  Cases_on `findQ c` >> simp [CL_familyKeyCheck_FueledM_def, CL_FueledM_ok_throw] >>
  Cases_on `x` >> simp [CL_FueledM_ok_throw] >>
  target_mono [target_family_telescope_mono, target_spine_mono]
QED

(* Lean: ConLeche.Cached.targetMajorPinsS_spec  Verify_Cached_TargetRecC.lean:191 *)
Theorem CL_Cached_targetMajorPinsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rP:num) (M:CL_TargetMajor).
       (M.member = NONE ==> CL_Cached_AllWS rP M.ds) ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_targetMajorPins_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env)
               rP
               M)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_targetMajorPins_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rP M)
                 v)))
Proof
  simp [CL_Triple_CheckCM_run, CL_targetMajorPins_CheckCM_def, CL_targetMajorPins_FueledM_def, CL_mkFEnv_env] >>
  rpt (gen_tac ORELSE disch_tac) >> Cases_on `M.member` >>
  gvs [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  `!n ci. CL_FEnv_findQ (CL_mkFEnv env) n = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type`
    by (rpt strip_tac >> fs [CL_EnvWF_def, CL_mkFEnv_findQ] >>
        metis_tac [CL_Env_findQ_mem, CL_ConstWF_def]) >>
  target_from_spec CL_Cached_targetPinTysS_spec [`env`, `rP`, `(M:CL_TargetMajor).ds`, `s0`, `s1`] >>
  target_from_spec CL_Cached_familyKeyCheckS_spec
    [`env`, `CL_FEnv_findQ (CL_mkFEnv env)`, `rP`, `(M:CL_TargetMajor).ind`, `(M:CL_TargetMajor).lvls`, `(M:CL_TargetMajor).ds`, `s1`, `s'`] >>
  simp [] >> irule target_runs_bind_at >> qexists_tac `()` >> simp [target_pin_mono, target_family_key_mono]
QED

(* Lean: ConLeche.Cached.targetRecPinsS_spec  Verify_Cached_TargetRecC.lean:207 *)
Theorem CL_Cached_targetRecPinsS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (block:CL_ConstantInfo list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    CL_Triple_CheckCM (CL_targetRecPins p block) (\(s:CL_Cached_CState). s = s0)
      (\(v:unit) (s':CL_Cached_CState).
         CL_Cached_CSOK mode F env s' /\ CL_Cached_Runs (CL_targetRecPins_FueledM p block) v)
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_blockSplit block` >>
  gvs [CL_targetRecPins_def, CL_targetRecPins_FueledM_def, CL_StateT_bind_throw,
       CL_StateT_throw_apply, CL_StateT_pure_apply, CL_Cached_Runs_def, CL_FueledM_bind_def,
       CL_FueledM_throw_def, CL_FueledM_pure_def, CL_Except_bind_simps] >>
  TRY (PairCases_on `x` >> gvs []) >>
  rpt (COND_CASES_TAC >>
       gvs [CL_StateT_throw_apply, CL_StateT_pure_apply, CL_Except_bind_simps])
QED
