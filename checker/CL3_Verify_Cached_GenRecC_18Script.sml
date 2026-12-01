Theory CL3_Verify_Cached_GenRecC_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_GenRec CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT3_Cached_StateC
  CL3_Verify_Mono_3 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.classRecTysOk_nil_left *)
Theorem CL_Cached_classRecTysOk_nil_left_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(g:CL_ClassGen) (k:num) (cvs:CL_ConstantVal list) (cls:num list).
          CL_classRecTysOk_FueledM ops fe g k [] cvs cls = CL_FueledM_pure []))
Proof
  simp [CL_classRecTysOk_FueledM_def]
QED

(* Aux: added instances of ConLeche.Cached.classRecTysOk_short₁ *)
Theorem CL_Cached_classRecTysOk_short1_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cls:num list).
          CL_classRecTysOk_FueledM ops fe g k (rc :: rcs) [] cls =
            CL_FueledM_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))))
Proof
  simp [CL_classRecTysOk_FueledM_def]
QED

(* Aux: added instances of ConLeche.Cached.classRecTysOk_short₂ *)
Theorem CL_Cached_classRecTysOk_short2_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cv:CL_ConstantVal) (cvs:CL_ConstantVal list).
          CL_classRecTysOk_FueledM ops fe g k (rc :: rcs) (cv :: cvs) [] =
            CL_FueledM_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))))
Proof
  simp [CL_classRecTysOk_FueledM_def]
QED

Theorem classRecTysOk18_mono_if[local]:
  CL_FueledM_ok (if b then x else y) <=>
  (if b then CL_FueledM_ok x else CL_FueledM_ok y)
Proof
  Cases_on ‘b’ >> simp []
QED

Theorem classRecTysOk18_throw_bind[local]:
  CL_FueledM_bind (CL_FueledM_throw e) f = CL_FueledM_throw e
Proof
  simp [CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_def]
QED

Theorem classRecTysOk18_unwrap_mono[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM x e)
Proof
  Cases_on ‘x’ >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem classRecTysOk18_ops_mono[local]:
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!env d a b. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)) /\
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e))
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono, CL_ensureSortCore_mono]
QED

Theorem classRecTysOk18_head_mono[local]:
  CL_FueledM_ok (CL_classRecTyOk_FueledM (CL_fueledOpsM mode) fe g k rc cv c)
Proof
  simp [CL_classRecTyOk_FueledM_def, CL_classRecTyCheck_FueledM_def,
        CL_classConstOk_FueledM_def, classRecTysOk18_throw_bind,
        classRecTysOk18_mono_if, CL_FueledM_ok_throw] >>
  rpt (FIRST [match_mp_tac CL_FueledM_ok_bind >> conj_tac,
              gen_tac, disch_tac, conj_tac,
              CHANGED_TAC (simp [classRecTysOk18_mono_if, classRecTysOk18_unwrap_mono,
                                 CL_FueledM_ok_pure, CL_FueledM_ok_throw,
                                 classRecTysOk18_ops_mono]), DISJ2_TAC])
QED

Theorem classRecTysOk18_list_mono[local]:
  !recs cvs cls. CL_FueledM_ok (CL_classRecTysOk_FueledM (CL_fueledOpsM mode) fe g k recs cvs cls)
Proof
  Induct >> simp [CL_classRecTysOk_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on ‘cvs’ >> Cases_on ‘cls’ >>
  simp [CL_classRecTysOk_FueledM_def, CL_FueledM_ok_throw, CL_FueledM_ok_pure,
        classRecTysOk18_head_mono] >>
  match_mp_tac CL_FueledM_ok_bind >> simp [classRecTysOk18_head_mono] >>
  gen_tac >> match_mp_tac CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure]
QED

Theorem classRecTysOk18_runs_cons[local]:
  CL_FueledM_ok p /\ CL_FueledM_ok q /\ CL_Cached_Runs p a /\ CL_Cached_Runs q xs ==>
  CL_Cached_Runs (CL_FueledM_bind p (\x. CL_FueledM_bind q (\ys. CL_FueledM_pure (x :: ys)))) (a :: xs)
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok, CL_FueledM_pure_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (qx_choose_then ‘f’ assume_tac) (qx_choose_then ‘g’ assume_tac)))) >>
  qexists_tac ‘MAX f g’ >>
  ‘f <= MAX f g /\ g <= MAX f g’ by (rw [arithmeticTheory.MAX_DEF] >> decide_tac) >>
  metis_tac [CL_FueledM_ok_def]
QED

(* Lean: ConLeche.Cached.classRecTysOkS_spec  Verify_Cached_GenRecC.lean:586 *)
Theorem CL_Cached_classRecTysOkS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(g:CL_ClassGen) (k:num) (recs:CL_RecShape list) (cvs:CL_ConstantVal list) (cls:num list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Cached_ListAll CL_Cached_TyClosed cvs ==>
       CL_Triple_CheckCM
         (CL_classRecTysOk_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            g
            k
            recs
            cvs
            cls)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantVal list) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_classRecTysOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) g k recs cvs
                 cls)
              v))
Proof
  gen_tac >> strip_tac >> gen_tac >> gen_tac >>
  Induct >> simp [CL_Triple_CheckCM_run, CL_classRecTysOk_CheckCM_def,
                  CL_classRecTysOk_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt gen_tac >> Cases_on ‘cvs’ >> Cases_on ‘cls’ >>
  simp [CL_Triple_CheckCM_run, CL_classRecTysOk_CheckCM_def, CL_classRecTysOk_FueledM_def,
        CL_StateT_throw_apply, CL_StateT_bind_ok, CL_StateT_pure_apply, CL_Cached_ListAll_cons_eq] >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >> gvs [CL_Triple_CheckCM_run] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_classRecTyOkS_spec) >>
  qpat_x_assum ‘!cvs cls s0. _’ (drule_all_then strip_assume_tac) >>
  simp [] >> irule classRecTysOk18_runs_cons >>
  simp [classRecTysOk18_head_mono, classRecTysOk18_list_mono]
QED
