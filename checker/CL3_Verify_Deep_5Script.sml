Theory CL3_Verify_Deep_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps
  CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_Shift_1 CL_Verify_EnvWF_1 CLT_Verify_EnvWF
  CL_Verify_InstSpine_1 CL_Verify_InferLemmas_1 CLT_Verify_Shift CLT3_Kernel_Error CLT3_Kernel_Env
  CLT3_Kernel_Core CLT3_Kernel_PropRead CLT_Kernel_PropRead CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Verify_InstSpine_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLeaves_1
  CL3_Verify_InferIOLeaves_2 CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2
  CL3_Verify_Inductives_GenDepth_3 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Verify_PropRead_1 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem unitLike_ctor_closed:
  !env nm (cv:CL_ConstantVal) np nFc ind us.
    CL_EnvWF env /\
    CL_Env_findQ env nm = SOME (CL_ConstantInfo_ctorInfo cv np nFc ind) ==>
    ~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)
Proof
  rpt gen_tac >> strip_tac >>
  `MEM (CL_ConstantInfo_ctorInfo cv np nFc ind) env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstWF env (CL_ConstantInfo_ctorInfo cv np nFc ind)` by metis_tac [CL_EnvWF_def] >>
  fs [CL_Expr_hasFvar_instantiateLevelParams, CL_ConstWF_def,
      CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.unitLikeShape_shiftFrom  Verify_Deep.lean:849 *)
Theorem CL_unitLikeShape_shiftFrom:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:num) (w:CL_Expr).
       CL_unitLikeShape env (CL_Expr_shiftFrom p w) =
         OPTION_MAP (\(x:CL_Expr # num). (CL_Expr_shiftFrom p (FST x), SND x)) (CL_unitLikeShape env w))
Proof
  rpt strip_tac >>
  simp [CL_unitLikeShape_def, CL_Expr_getAppFn_shiftFrom,
        CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn w` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (COND_CASES_TAC >> simp [] >> NO_TAC) >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >>
  imp_res_tac unitLike_ctor_closed >>
  fs [CL_unitFieldTele_shiftFrom, OPTION_MAP_COMPOSE, o_DEF]
QED

(* Lean: ConLeche.unitLikeShape_WScoped  Verify_Deep.lean:891 *)
Theorem CL_unitLikeShape_WScoped:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (w:CL_Expr) (tele:CL_Expr) (n:num).
       CL_Expr_WScoped d w ==> CL_unitLikeShape env w = SOME (tele, n) ==> CL_Expr_WScoped d tele)
Proof
  rpt strip_tac >> drule CL_unitLikeShape_some >> strip_tac >>
  irule CL_unitFieldTele_WScoped >>
  metis_tac [unitLike_ctor_closed, CL_Expr_WScoped_getAppArgs]
QED

(* Lean: ConLeche.unitLikeStruct_shift  Verify_Deep.lean:900 *)
Theorem CL_unitLikeStruct_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
       (!(d:num) (e:CL_Expr).
          p <= d ==> CL_Expr_WScoped d e ==> ul (d + 1) (CL_Expr_shiftFrom p e) = ul d e) ==>
       (!(d:num) (w:CL_Expr).
          p <= d ==>
          CL_Expr_WScoped d w ==>
          CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel) ul env (d + 1) (CL_Expr_shiftFrom p w) =
            CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel) ul env d w))
Proof
  rpt strip_tac >>
  simp [CL_unitLikeStruct_CheckM_def, CL_unitLikeShape_shiftFrom] >>
  Cases_on `CL_unitLikeShape env w` >> simp [] >> PairCases_on `x` >> simp [] >>
  irule CL_unitLikeFields_shift >> metis_tac [CL_unitLikeShape_WScoped]
QED

Theorem unitLike_bind_whnf_shift:
  !mode eager env fuel p d e g g'.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\
    (!a. CL_Expr_WScoped d a ==> g' (CL_Expr_shiftFrom p a) = g a) ==>
    CL_Except_bind ((CL_pureFns mode eager env fuel).whnf (d + 1) (CL_Expr_shiftFrom p e)) g' =
    CL_Except_bind ((CL_pureFns mode eager env fuel).whnf d e) g
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM CL_whnf_def] >>
  irule CL_bind_congr >> qexists_tac `CL_Expr_shiftFrom p` >>
  conj_tac >> TRY (fs [CL_ShiftClaims_def, CL_WhnfShift_def] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum irule >> metis_tac [CL_whnf_WScoped]
QED

Theorem unitLike_bind_inferIO_shift:
  !mode eager env fuel p d e g g'.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\
    (!a. CL_Expr_WScoped d a ==> g' (CL_Expr_shiftFrom p a) = g a) ==>
    CL_Except_bind ((CL_pureFns mode eager env fuel).inferIO (d + 1) (CL_Expr_shiftFrom p e)) g' =
    CL_Except_bind ((CL_pureFns mode eager env fuel).inferIO d e) g
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM CL_inferTypeIO_def] >>
  irule CL_bind_congr >> qexists_tac `CL_Expr_shiftFrom p` >>
  conj_tac >> TRY (fs [CL_ShiftClaims_def, CL_InferIOShift_def] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum irule >> metis_tac [CL_inferTypeIO_WScoped]
QED

Theorem unitLike_bind_infer_shift:
  !mode eager env fuel p d e g g'.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\
    (!a. CL_Expr_WScoped d a ==> g' (CL_Expr_shiftFrom p a) = g a) ==>
    CL_Except_bind ((CL_pureFns mode eager env fuel).infer (d + 1) (CL_Expr_shiftFrom p e)) g' =
    CL_Except_bind ((CL_pureFns mode eager env fuel).infer d e) g
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM CL_inferTypeCore_def] >>
  irule CL_bind_congr >> qexists_tac `CL_Expr_shiftFrom p` >>
  conj_tac >> TRY (fs [CL_ShiftClaims_def, CL_InferShift_def] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum irule >> metis_tac [CL_inferTypeCore_WScoped]
QED

Theorem unitLike_defeq_shift:
  !mode eager env fuel p d a b.
    CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d a /\ CL_Expr_WScoped d b ==>
    (CL_pureFns mode eager env fuel).defeq (d + 1) (CL_Expr_shiftFrom p a) (CL_Expr_shiftFrom p b) =
    (CL_pureFns mode eager env fuel).defeq d a b
Proof
  REWRITE_TAC [GSYM CL_isDefEqCore_def] >>
  simp [CL_ShiftClaims_def, CL_DefEqShift_def]
QED

(* Lean: ConLeche.unitLikeLoop_shift  Verify_Deep.lean:915 *)
Theorem CL_unitLikeLoop_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (f:num) (d:num) (TT:CL_Expr).
       p <= d ==>
       CL_Expr_WScoped d TT ==>
       CL_unitLikeLoop_CheckM (CL_pureFns mode eager env fuel) env f (d + 1) (CL_Expr_shiftFrom p TT) =
         CL_unitLikeLoop_CheckM (CL_pureFns mode eager env fuel) env f d TT)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  Induct_on `f` >> simp [CL_unitLikeLoop_CheckM_def] >>
  rpt strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  qx_gen_tac `ww` >> strip_tac >>
  `CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel)
     (CL_unitLikeLoop_CheckM (CL_pureFns mode eager env fuel) env f)
     env (d + 1) (CL_Expr_shiftFrom p ww) =
   CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel)
     (CL_unitLikeLoop_CheckM (CL_pureFns mode eager env fuel) env f)
     env d ww` by (irule CL_unitLikeStruct_shift >> simp []) >>
  Cases_on `ww` >> fs [CL_Expr_shiftFrom_def, CL_Expr_WScoped_def] >>
  TRY (COND_CASES_TAC >> fs [] >> NO_TAC) >>
  `p <= d + 1` by decide_tac >>
  qpat_x_assum `p <= d` (fn h =>
    REWRITE_TAC [GSYM (MATCH_MP CL_Expr_shiftFrom_instantiate1 h)] >> assume_tac h) >>
  ONCE_REWRITE_TAC [DECIDE ``!d:num. d + 2 = (d + 1) + 1``] >>
  first_x_assum irule >> simp [] >> metis_tac [CL_Expr_WScoped_instantiate1]
QED

(* Lean: ConLeche.structUnitCert_shift  Verify_Deep.lean:941 *)
Theorem CL_structUnitCert_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_structUnitCert_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_structUnitCert_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >> simp [CL_structUnitCert_CheckM_def] >>
  irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  gen_tac >> strip_tac >> simp [CL_isForallE_shiftFrom, CL_ioNeutral_shiftFrom] >>
  IF_CASES_TAC >> simp [] >>
  irule CL_bind_congr_eq >> simp [CL_unitLikeLoop_shift] >>
  gen_tac >> strip_tac >> IF_CASES_TAC >> simp [] >>
  irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  gen_tac >> strip_tac >> simp [CL_isForallE_shiftFrom, CL_ioNeutral_shiftFrom] >>
  IF_CASES_TAC >> simp [unitLike_defeq_shift]
QED

(* Lean: ConLeche.etaCert_shift  Verify_Deep.lean:967 *)
Theorem CL_etaCert_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(ty1:CL_Expr) (body1:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d ty1 ==>
          CL_Expr_WScoped d body1 ==>
          CL_Expr_WScoped d b ==>
          CL_etaCert_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p ty1)
            (CL_Expr_shiftFrom p body1)
            (CL_Expr_shiftFrom p b) =
            CL_etaCert_CheckM mode (CL_pureFns mode eager env fuel) env d ty1 body1 b))
Proof
  rpt strip_tac >> simp [CL_etaCert_CheckM_def, CL_ioNeutral_shiftFrom] >>
  IF_CASES_TAC >> simp [] >>
  irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  qx_gen_tac `ww` >> strip_tac >>
  Cases_on `ww` >> fs [CL_Expr_shiftFrom_def, CL_Expr_WScoped_def] >>
  TRY (COND_CASES_TAC >> simp [] >> NO_TAC) >>
  rename1 `(CL_pureFns mode eager env fuel).defeq d ty2 ty1` >>
  rename1 `(CL_pureFns mode eager env fuel).defeq (d + 1) _ (CL_Expr_instantiate1 cod2 (CL_Expr_fvar d ty1) 0)` >>
  irule CL_bind_congr_eq >> simp [unitLike_defeq_shift] >>
  gen_tac >> strip_tac >> IF_CASES_TAC >> simp [] >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) /\
   CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 cod2 (CL_Expr_fvar d ty1) 0)` by
    metis_tac [CL_Expr_WScoped_instantiate1] >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_app b (CL_Expr_fvar d ty1))` by
    (simp [CL_Expr_WScoped_def] >> metis_tac [CL_Expr_WScoped_mono, DECIDE ``d <= d + 1:num``]) >>
  `p <= d + 1` by decide_tac >>
  `CL_Expr_shiftFrom p (CL_Expr_app b (CL_Expr_fvar d ty1)) =
   CL_Expr_app (CL_Expr_shiftFrom p b) (CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p ty1))` by
    simp [CL_Expr_shiftFrom_def] >>
  qpat_x_assum `CL_Expr_shiftFrom p (CL_Expr_app _ _) = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `p <= d` (fn h =>
    REWRITE_TAC [GSYM (MATCH_MP CL_Expr_shiftFrom_instantiate1 h)] >> assume_tac h) >>
  let
    val next = REWRITE_RULE [DECIDE ``!d:num. (d + 1) + 1 = d + 2``] o Q.SPECL [`mode`,`eager`,`env`,`fuel`,`p`,`d + 1`]
    val deq = next unitLike_defeq_shift
    val inf = next unitLike_bind_infer_shift
  in
    irule CL_bind_congr_eq >> simp [deq] >>
    gen_tac >> strip_tac >> IF_CASES_TAC >> simp [] >> IF_CASES_TAC >> simp [] >>
    irule inf >> simp [] >>
    gen_tac >> strip_tac >> simp [deq]
  end
QED

(* Lean: ConLeche.stuckIrrel_shift  Verify_Deep.lean:1020 *)
Theorem CL_stuckIrrel_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_stuckIrrel_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_stuckIrrel_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >>
  simp [CL_stuckIrrel_CheckM_def, CL_structEtaCert_shift,
        CL_structUnitCert_shift, CL_proofIrrel_shift]
QED

(* Lean: ConLeche.propIrrel_shift  Verify_Deep.lean:1038 *)
Theorem CL_propIrrel_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_propIrrel_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_propIrrel_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >>
  simp [CL_propIrrel_CheckM_def, CL_notProofFast_shiftFrom, CL_isProofFast_shiftFrom] >>
  IF_CASES_TAC >> simp [] >> IF_CASES_TAC >> simp [] >>
  irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  qx_gen_tac `wwa` >> strip_tac >>
  Cases_on `wwa` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (COND_CASES_TAC >> simp [] >> NO_TAC) >>
  irule CL_bind_congr_eq >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_inferIO_shift >> simp [] >>
  gen_tac >> strip_tac >> irule unitLike_bind_whnf_shift >> simp [] >>
  qx_gen_tac `wwb` >> strip_tac >>
  Cases_on `wwb` >> simp [CL_Expr_shiftFrom_def] >> COND_CASES_TAC >> simp []
QED
