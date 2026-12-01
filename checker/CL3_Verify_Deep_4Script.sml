Theory CL3_Verify_Deep_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CL_Verify_Shift_1 CLT_Kernel_CoreDefs CLT_Verify_EnvWF
  CLT_Verify_Shift CLT_Kernel_Level CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_CoreDefs_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLeaves_1 CL3_Verify_InferIOLeaves_2
  CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2 CL3_Verify_Inductives_GenDepth_3
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep4_etaProjs_scoped[local]:
  !d b c n x. CL_Expr_WScoped d b ==> MEM x (CL_etaProjs c b n) ==>
    CL_Expr_WScoped d x
Proof
  simp [CL_etaProjs_def, MEM_MAP, PULL_EXISTS, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.structEtaCertWith_shift  Verify_Deep.lean:657 *)
Theorem CL_structEtaCertWith_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_Expr_WScoped d wtb ==>
          CL_structEtaCertWith_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b)
            (CL_Expr_shiftFrom p wtb) =
            CL_structEtaCertWith_CheckM (CL_pureFns mode eager env fuel) env d a b wtb))
Proof
  rpt strip_tac >>
  simp [CL_structEtaCertWith_CheckM_def, CL_Expr_getAppFn_shiftFrom,
        CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn a` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp []) >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  IF_CASES_TAC >> simp [] >>
  Cases_on `CL_Expr_getAppFn wtb` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp []) >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  `!n. CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env (d+1)
         (MAP (CL_Expr_shiftFrom p) (TAKE n (CL_Expr_getAppArgs a)))
         (MAP (CL_Expr_shiftFrom p) (CL_Expr_getAppArgs wtb)) =
       CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env d
         (TAKE n (CL_Expr_getAppArgs a)) (CL_Expr_getAppArgs wtb)` by
    (gen_tac >> irule CL_defEqList_shift >>
     metis_tac [CL_Expr_WScoped_getAppArgs, MEM_TAKE]) >>
  `!n m c. CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env (d+1)
         (MAP (CL_Expr_shiftFrom p) (DROP n (CL_Expr_getAppArgs a)))
         (MAP (CL_Expr_shiftFrom p) (CL_etaProjs c b m)) =
       CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env d
         (DROP n (CL_Expr_getAppArgs a)) (CL_etaProjs c b m)` by
    (rpt gen_tac >> irule CL_defEqList_shift >>
     metis_tac [CL_Expr_WScoped_getAppArgs, MEM_DROP_IMP, deep4_etaProjs_scoped]) >>
  simp [GSYM MAP_TAKE, GSYM MAP_DROP, CL_etaProjs_shift]
QED

(* Lean: ConLeche.etaCtorShape_shiftFrom  Verify_Deep.lean:717 *)
Theorem CL_etaCtorShape_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr). CL_etaCtorShape env (CL_Expr_shiftFrom p e) <=> CL_etaCtorShape env e
Proof
  rpt gen_tac >>
  simp [CL_etaCtorShape_def, CL_Expr_getAppFn_shiftFrom, CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.etaCtorPartial_shiftFrom  Verify_Deep.lean:727 *)
Theorem CL_etaCtorPartial_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr). CL_etaCtorPartial env (CL_Expr_shiftFrom p e) = CL_etaCtorPartial env e
Proof
  rpt gen_tac >>
  simp [CL_etaCtorPartial_def, CL_Expr_getAppFn_shiftFrom, CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

Theorem deep4_bind_inferIO[local]:
  !mode eager env fuel p d e (f:CL_Expr -> (CL_CheckError,'a) CL_Except) g.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\ (!v. CL_Expr_WScoped d v ==> f (CL_Expr_shiftFrom p v) = g v) ==>
    CL_Except_bind ((CL_pureFns mode eager env fuel).inferIO (d+1) (CL_Expr_shiftFrom p e)) f =
    CL_Except_bind ((CL_pureFns mode eager env fuel).inferIO d e) g
Proof
  rpt gen_tac >> strip_tac >> simp [GSYM CL_inferTypeIO_def] >>
  `CL_inferTypeIO mode eager env fuel (d+1) (CL_Expr_shiftFrom p e) =
    CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeIO mode eager env fuel d e)` by
      fs [CL_ShiftClaims_def, CL_InferIOShift_def] >>
  Cases_on `CL_inferTypeIO mode eager env fuel d e` >>
  gvs [CL_Except_map_def, CL_Except_bind_def] >>
  first_x_assum irule >> metis_tac [CL_inferTypeIO_WScoped]
QED

Theorem deep4_bind_whnf[local]:
  !mode eager env fuel p d e (f:CL_Expr -> (CL_CheckError,'a) CL_Except) g.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\ (!v. CL_Expr_WScoped d v ==> f (CL_Expr_shiftFrom p v) = g v) ==>
    CL_Except_bind ((CL_pureFns mode eager env fuel).whnf (d+1) (CL_Expr_shiftFrom p e)) f =
    CL_Except_bind ((CL_pureFns mode eager env fuel).whnf d e) g
Proof
  rpt gen_tac >> strip_tac >> simp [GSYM CL_whnf_def] >>
  `CL_whnf mode eager env fuel (d+1) (CL_Expr_shiftFrom p e) =
    CL_Except_map (CL_Expr_shiftFrom p) (CL_whnf mode eager env fuel d e)` by
      fs [CL_ShiftClaims_def, CL_WhnfShift_def] >>
  Cases_on `CL_whnf mode eager env fuel d e` >>
  gvs [CL_Except_map_def, CL_Except_bind_def] >>
  first_x_assum irule >> metis_tac [CL_whnf_WScoped]
QED

(* Lean: ConLeche.structEtaFull_shift  Verify_Deep.lean:737 *)
Theorem CL_structEtaFull_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_structEtaFull_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_structEtaFull_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >> simp [CL_structEtaFull_CheckM_def, CL_etaCtorShape_shiftFrom] >>
  IF_CASES_TAC >> simp [] >>
  irule deep4_bind_inferIO >> simp [] >> rpt strip_tac >>
  irule deep4_bind_whnf >> simp [] >> rpt strip_tac >>
  irule CL_structEtaCertWith_shift >> simp []
QED

(* Lean: ConLeche.structEtaExpand_shift  Verify_Deep.lean:754 *)
Theorem CL_structEtaExpand_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
       p <= d ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d t ==>
       CL_structEtaExpand_CheckM (CL_pureFns mode eager env fuel) env k (d + 1) (CL_Expr_shiftFrom p a)
         (CL_Expr_shiftFrom p b)
         (CL_Expr_shiftFrom p t) =
         CL_structEtaExpand_CheckM (CL_pureFns mode eager env fuel) env k d a b t)
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> Induct_on `k` >-
    (simp [CL_structEtaExpand_CheckM_def, CL_structEtaFull_shift]) >>
  rpt gen_tac >> Cases_on `t` >>
  simp [CL_structEtaExpand_CheckM_def, CL_Expr_shiftFrom_def, CL_Expr_WScoped_def] >>
  TRY (IF_CASES_TAC >> simp [CL_structEtaExpand_CheckM_def] >> NO_TAC) >>
  rpt strip_tac >>
  rename1 `CL_Expr_fvar d dom` >>
  rename1 `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0` >>
  qpat_x_assum `!d a b t. _`
    (qspecl_then [`d+1`, `CL_Expr_app a (CL_Expr_fvar d dom)`,
      `CL_Expr_app b (CL_Expr_fvar d dom)`,
      `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`] mp_tac) >>
  `p <= d+1` by decide_tac >>
  simp [CL_Expr_shiftFrom_instantiate1, CL_Expr_shiftFrom_def,
        CL_Expr_WScoped_def, CL_Expr_WScoped_instantiate1] >>
  metis_tac [CL_Expr_WScoped_mono, LESS_EQ_ADD]
QED

(* Lean: ConLeche.structEtaCert_shift  Verify_Deep.lean:782 *)
Theorem CL_structEtaCert_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_structEtaCert_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_structEtaCert_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >> simp [CL_structEtaCert_CheckM_def, CL_etaCtorShape_shiftFrom,
    CL_etaCtorPartial_shiftFrom, CL_ioNeutral_shiftFrom] >>
  Cases_on `CL_etaCtorShape env a` >> simp [CL_structEtaFull_shift] >>
  Cases_on `CL_etaCtorPartial env a` >> simp [] >>
  Cases_on `CL_Expr_ioNeutral b` >> simp [] >>
  irule deep4_bind_inferIO >> simp [] >> rpt strip_tac >>
  irule deep4_bind_inferIO >> simp [] >> rpt strip_tac >>
  simp [GSYM CL_isDefEqCore_def] >>
  `CL_DefEqShift mode eager env fuel` by fs [CL_ShiftClaims_def] >>
  fs [CL_DefEqShift_def, CL_structEtaExpand_shift]
QED

(* Lean: ConLeche.isPropType_shift  Verify_Deep.lean:808 *)
Theorem CL_isPropType_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(TT:CL_Expr).
          CL_Expr_WScoped d TT ==>
          CL_isPropType_CheckM (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p TT) =
            CL_isPropType_CheckM (CL_pureFns mode eager env fuel) d TT))
Proof
  rpt strip_tac >> simp [CL_isPropType_CheckM_def] >>
  irule deep4_bind_inferIO >> simp [] >> rpt strip_tac >>
  irule deep4_bind_whnf >> simp [] >> rpt strip_tac >>
  rename1 `CL_Expr_shiftFrom p w` >>
  Cases_on `w` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.unitLikeFields_shift  Verify_Deep.lean:822 *)
Theorem CL_unitLikeFields_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
       (!(d:num) (e:CL_Expr).
          p <= d ==> CL_Expr_WScoped d e ==> ul (d + 1) (CL_Expr_shiftFrom p e) = ul d e) ==>
       (!(n:num) (d:num) (t:CL_Expr).
          p <= d ==>
          CL_Expr_WScoped d t ==>
          CL_unitLikeFields_CheckM (CL_pureFns mode eager env fuel) ul n (d + 1) (CL_Expr_shiftFrom p t) =
            CL_unitLikeFields_CheckM (CL_pureFns mode eager env fuel) ul n d t))
Proof
  rpt gen_tac >> rpt disch_tac >> ntac 2 gen_tac >> disch_tac >> Induct_on `n` >-
    simp [CL_unitLikeFields_CheckM_def] >>
  rpt gen_tac >> Cases_on `t` >>
  simp [CL_unitLikeFields_CheckM_def, CL_Expr_shiftFrom_def, CL_Expr_WScoped_def] >>
  TRY (IF_CASES_TAC >> simp [CL_unitLikeFields_CheckM_def] >> NO_TAC) >>
  rpt strip_tac >>
  rename1 `CL_isPropType_CheckM _ d dom` >>
  rename1 `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0` >>
  `p <= d+1` by decide_tac >>
  `CL_Expr_WScoped (d+1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)` by
    simp [CL_Expr_WScoped_instantiate1] >>
  qpat_x_assum `!d t. _` (qspecl_then [`d+1`,
      `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`] mp_tac) >>
  simp [CL_Expr_shiftFrom_instantiate1, CL_isPropType_shift] >>
  disch_then (fn th => simp [th])
QED
