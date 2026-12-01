Theory CL3_Verify_InferLemmas_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Name CL_Verify_InferLemmas_1 CL_Verify_Shift_1 CLT_Kernel_Level
  CLT_Verify_EnvWF CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InstSpine_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem unit_eta_true_if[local]:
  ((if c then m else CL_Except_ok F) = CL_Except_ok T <=>
    c /\ m = CL_Except_ok T) /\
  ((if c then CL_Except_ok F else m) = CL_Except_ok T <=>
    ~c /\ m = CL_Except_ok T)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.structUnitCert_inv  Verify_InferLemmas.lean:1961 *)
Theorem CL_structUnitCert_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_structUnitCertFueled mode eager env fuel d a b = CL_Except_ok T ==>
    (?(ta:CL_Expr) (wta:CL_Expr) (tb:CL_Expr) (wtb:CL_Expr).
       CL_inferTypeIO mode eager env fuel d a = CL_Except_ok ta /\
       CL_whnf mode eager env fuel d ta = CL_Except_ok wta /\
       (CL_Expr_isForallE wta ==> CL_Expr_ioNeutral a) /\
       CL_unitLikeLoopFueled mode eager env fuel CL_unitLikeFuel d wta = CL_Except_ok T /\
       CL_inferTypeIO mode eager env fuel d b = CL_Except_ok tb /\
       CL_whnf mode eager env fuel d tb = CL_Except_ok wtb /\
       (CL_Expr_isForallE wtb ==> CL_Expr_ioNeutral b) /\
       CL_isDefEqCore mode eager env fuel d wta wtb = CL_Except_ok T)
Proof
  simp [CL_structUnitCertFueled_def, CL_structUnitCert_CheckM_def,
        CL_Except_bind_ok, unit_eta_true_if, GSYM CL_inferTypeIO_def,
        CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, GSYM CL_unitLikeLoopFueled_def, GSYM CL_isDefEqCore_def] >>
  rpt strip_tac >> metis_tac []
QED

(* Lean: ConLeche.etaCert_inv  Verify_InferLemmas.lean:2027 *)
Theorem CL_etaCert_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty1:CL_Expr) (body1:CL_Expr) (b:CL_Expr).
    CL_etaCertFueled mode eager env fuel d ty1 body1 b = CL_Except_ok T ==>
    CL_Expr_ioNeutral b /\
    (?(tb:CL_Expr) (ty2:CL_Expr) (fb:CL_Expr).
       CL_inferTypeIO mode eager env fuel d b = CL_Except_ok tb /\
       CL_whnf mode eager env fuel d tb = CL_Except_ok (CL_Expr_forallE ty2 fb) /\
       CL_isDefEqCore mode eager env fuel d ty2 ty1 = CL_Except_ok T /\
       CL_isDefEqCore mode eager env fuel (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0)
         (CL_Expr_app b (CL_Expr_fvar d ty1)) =
         CL_Except_ok T /\
       (CL_CheckMode_verifiedChecks mode ==>
        (?(t1:CL_Expr).
           CL_inferTypeCore mode eager env fuel (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) =
             CL_Except_ok t1 /\
           CL_isDefEqCore mode eager env fuel (d + 1) t1 (CL_Expr_instantiate1 fb (CL_Expr_fvar d ty1) 0) =
             CL_Except_ok T)))
Proof
  simp [CL_etaCertFueled_def, CL_etaCert_CheckM_def, CL_Except_bind_ok,
        unit_eta_true_if, GSYM CL_inferTypeIO_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `(CL_pureFns mode eager env fuel).whnf d tb = CL_Except_ok wtb` >>
  Cases_on `wtb` >> fs [] >>
  Cases_on `CL_CheckMode_verifiedChecks mode` >>
  fs [CL_Except_bind_ok, unit_eta_true_if, GSYM CL_isDefEqCore_def,
      GSYM CL_inferTypeCore_def] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCore_proj_inv  Verify_InferLemmas.lean:2101 *)
Theorem CL_inferTypeCore_proj_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_proj sn i e) = CL_Except_ok t ==>
    (?(tpe:CL_Expr) (te:CL_Expr) (TT:CL_Name) (us:CL_Level list) (entry:CL_ProjEntry).
       CL_inferTypeCore mode eager env fuel d e = CL_Except_ok tpe /\
       CL_whnf mode eager env fuel d tpe = CL_Except_ok te /\
       CL_Expr_getAppFn te = CL_Expr_const TT us /\
       CL_Env_findProjQ env TT i = SOME entry /\
       LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
       LENGTH us = LENGTH entry.levelParams /\
       CL_checkProjGuard_CheckM (CL_pureFns mode eager env fuel).inferIO
         (CL_pureFns mode eager env fuel).whnf
         env
         entry
         us =
         CL_Except_ok () /\
       t = CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) e /\
       TT = sn)
Proof
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Except_bind_ok,
        GSYM CL_inferTypeCore_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `(CL_pureFns mode eager env fuel).whnf d tpe = CL_Except_ok te` >>
  Cases_on `CL_Expr_getAppFn te` >> fs [] >>
  rename1 `CL_Expr_getAppFn te = CL_Expr_const TT us` >>
  Cases_on `CL_Env_findProjQ env TT i` >> fs [] >>
  rename1 `CL_Env_findProjQ env TT i = SOME (entry:CL_ProjEntry)` >>
  qpat_x_assum `(if _ then _ else _) = CL_Except_ok _` mp_tac >>
  IF_CASES_TAC >> fs [CL_Except_bind_ok, oneTheory.one] >>
  strip_tac >> qexists_tac `entry` >> gvs []
QED

(* Lean: ConLeche.ProjEntry.typeAt_shiftFrom  Verify_InferLemmas.lean:2225 *)
Theorem CL_ProjEntry_typeAt_shiftFrom:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME entry ==>
       (!(us:CL_Level list) (p:num) (targs:CL_Expr list).
          LENGTH targs = entry.numParams ==>
          (!(pe:CL_Expr).
             CL_Expr_shiftFrom p (CL_ProjEntry_typeAt entry us targs pe) =
               CL_ProjEntry_typeAt entry us (MAP (CL_Expr_shiftFrom p) targs) (CL_Expr_shiftFrom p pe))))
Proof
  rpt strip_tac >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)`
    by metis_tac [CL_projEntry_body_hasFvar] >>
  simp [CL_ProjEntry_typeAt_eq_instSpine, CL_shiftFrom_instSpine,
        MAP_APPEND, CL_Expr_shiftFrom_eq_self_of_not_hasFvar]
QED
