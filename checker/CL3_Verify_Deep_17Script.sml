Theory CL3_Verify_Deep_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Core CL_Verify_Shift_1
  CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_EnvWF CLT_Verify_Shift CLT_Kernel_CoreDefs
  CL_Verify_StrLitExpr_1 CL_Verify_InferLemmas_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Deep_1
  CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7
  CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11 CL3_Verify_Deep_12
  CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun deep17_input th (goal as (_, w)) =
  if boolSyntax.is_eq w then
    (irule (CONV_RULE (DEPTH_CONV ETA_CONV) th) >> simp []) goal
  else ALL_TAC goal;

val deep17_cont =
  rename1 `CL_lazyDeltaStep_CheckM mode _ env d a b =
           CL_Except_ok (CL_DeltaStep_cont x y)` >>
  qspecl_then [`mode`, `eager`, `env`, `fuel`] mp_tac CL_lazyDeltaStep_WScoped >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`d`, `a`, `b`, `x`, `y`] mp_tac) >>
  simp [] >> strip_tac >> first_x_assum irule >> simp [];

Theorem deep17_bind_map[local]:
  !f m m' g g' h.
    m' = CL_Except_map f m /\
    (!v. m = CL_Except_ok v ==> g' (f v) = CL_Except_map h (g v)) ==>
    CL_Except_bind m' g' = CL_Except_map h (CL_Except_bind m g)
Proof
  rpt gen_tac >> Cases_on `m` >>
  simp [CL_Except_map_def, CL_Except_bind_simps] >> metis_tac []
QED

Theorem deep17_bind_same_map[local]:
  m' = m /\ (!v. m = CL_Except_ok v ==> g' v = CL_Except_map h (g v)) ==>
  CL_Except_bind m' g' = CL_Except_map h (CL_Except_bind m g)
Proof
  Cases_on `m` >> simp [CL_Except_map_def, CL_Except_bind_simps] >> metis_tac []
QED

Theorem deep17_defeq_shift[local]:
  CL_ShiftClaims mode eager env fuel /\ p <= d /\
  CL_Expr_WScoped d a /\ CL_Expr_WScoped d b ==>
  (CL_pureFns mode eager env fuel).defeq (d + 1) (CL_Expr_shiftFrom p a)
    (CL_Expr_shiftFrom p b) = (CL_pureFns mode eager env fuel).defeq d a b
Proof
  simp [GSYM CL_isDefEqCore_def, CL_ShiftClaims_def, CL_DefEqShift_def] >>
  metis_tac []
QED

Theorem deep17_reduceNatIf_scoped[local]:
  (if g then CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env d e
   else CL_Except_ok NONE) = CL_Except_ok (SOME v) ==>
  CL_Expr_WScoped d v
Proof
  strip_tac >> drule CL_reduceNatIf_some >>
  simp [GSYM CL_reduceNatFueled_def] >> strip_tac >>
  drule CL_reduceNat_inv >> strip_tac >> gvs [CL_Expr_WScoped_def]
QED

Theorem deep17_map_simps[local]:
  CL_Except_map f (CL_Except_error e) = CL_Except_error e /\
  CL_Except_map f (CL_Except_ok v) = CL_Except_ok (f v)
Proof
  simp [CL_Except_map_def]
QED

(* Lean: ConLeche.lazyDeltaReduction_shift  Verify_Deep.lean:2554 *)
Theorem CL_lazyDeltaReduction_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(n:num) (p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_lazyDeltaReduction_CheckM mode eager (CL_pureFns mode eager env fuel) env (d + 1) n
            (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_Except_map (CL_LazyRes_mapE (CL_Expr_shiftFrom p))
              (CL_lazyDeltaReduction_CheckM mode eager (CL_pureFns mode eager env fuel) env d n a b)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> Induct_on `n`
  >- simp [CL_lazyDeltaReduction_CheckM_def, deep17_map_simps] >>
  rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_lazyDeltaReduction_CheckM_def] >>
  irule deep17_bind_same_map >> conj_tac >> deep17_input CL_defeqOffset_shift >>
  qx_gen_tac `o1` >> disch_tac >> Cases_on `o1` >>
  simp [deep17_map_simps, CL_LazyRes_mapE_def, CL_Expr_hasFvar_shiftFrom] >>
  irule deep17_bind_map >> qexists_tac `OPTION_MAP (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_reduceNatIf_shift >>
  qx_gen_tac `oa` >> disch_tac >> Cases_on `oa` >> simp []
  >- (
    irule deep17_bind_map >> qexists_tac `OPTION_MAP (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_reduceNatIf_shift >>
    qx_gen_tac `ob` >> disch_tac >> Cases_on `ob` >> simp []
    >- (
      irule deep17_bind_map >> qexists_tac `CL_DeltaStep_mapE (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_lazyDeltaStep_shift >>
      qx_gen_tac `st` >> disch_tac >> Cases_on `st` >>
      simp [CL_DeltaStep_mapE_def, deep17_map_simps, CL_LazyRes_mapE_def] >>
      deep17_cont
    ) >>
    drule deep17_reduceNatIf_scoped >> strip_tac >>
    irule deep17_bind_same_map >> simp [deep17_defeq_shift, deep17_map_simps, CL_LazyRes_mapE_def]
  ) >>
  drule deep17_reduceNatIf_scoped >> strip_tac >>
  irule deep17_bind_same_map >> simp [deep17_defeq_shift, deep17_map_simps, CL_LazyRes_mapE_def]
QED

Theorem deep17_bind_congr[local]:
  !f m m' g g'.
    m' = CL_Except_map f m /\ (!v. m = CL_Except_ok v ==> g' (f v) = g v) ==>
    CL_Except_bind m' g' = CL_Except_bind m g
Proof
  rpt gen_tac >> Cases_on `m` >>
  simp [CL_Except_map_def, CL_Except_bind_simps] >> metis_tac []
QED

Theorem deep17_reduceProjCore_scoped[local]:
  !mode eager env fuel d sn i e v.
  CL_EnvWF env /\ CL_Expr_WScoped d e /\
  CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env d sn i e =
    CL_Except_ok (SOME v) ==>
  CL_Expr_WScoped d v
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
         CL_Expr_WScoped d x ==> CL_Expr_WScoped d y` by
    (qspecl_then [`mode`, `eager`, `env`] mp_tac CL_whnf_WScoped >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`fuel`, `d`] ACCEPT_TAC)) >>
  qspecl_then [`mode`, `eager`, `env`, `fuel`, `d`, `sn`, `i`, `e`, `v`,
              `CL_Expr_WScoped d`] mp_tac CL_reduceProjCore_pres >>
  impl_tac >- (qspec_then `d` ACCEPT_TAC CL_Expr_WScoped_getAppArgs) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  simp [CL_reduceProjCoreFueled_def, CL_strLitToConstructor_WScoped]
QED

(* Lean: ConLeche.lazyDeltaProjReduction_shift  Verify_Deep.lean:2621 *)
Theorem CL_lazyDeltaProjReduction_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(sn:CL_Name) (i:num) (n:num) (p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_lazyDeltaProjReduction_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) sn i n
            (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_lazyDeltaProjReduction_CheckM mode (CL_pureFns mode eager env fuel) env d sn i n a b))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> gen_tac >> Induct_on `n`
  >- simp [CL_lazyDeltaProjReduction_CheckM_def] >>
  rpt strip_tac >> ONCE_REWRITE_TAC [CL_lazyDeltaProjReduction_CheckM_def] >>
  irule deep17_bind_congr >> qexists_tac `CL_DeltaStep_mapE (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_lazyDeltaStep_shift >>
  qx_gen_tac `st` >> disch_tac >> Cases_on `st` >> simp [CL_DeltaStep_mapE_def] >>
  TRY (qmatch_goalsub_rename_tac `CL_lazyDeltaProjReduction_CheckM _ _ _ _ _ _ n _ _` >>
    deep17_cont >> NO_TAC) >>
  (irule deep17_bind_congr >> qexists_tac `OPTION_MAP (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_reduceProjCore_shift >>
  qx_gen_tac `ox` >> disch_tac >> Cases_on `ox` >> simp [deep17_defeq_shift] >>
  (irule deep17_bind_congr >> qexists_tac `OPTION_MAP (CL_Expr_shiftFrom p)` >> conj_tac >> deep17_input CL_reduceProjCore_shift >>
  qx_gen_tac `oy` >> disch_tac >> Cases_on `oy` >> simp [deep17_defeq_shift] >>
  rename1 `CL_reduceProjCore_CheckM mode _ env d sn i a = CL_Except_ok (SOME x)` >>
  rename1 `CL_reduceProjCore_CheckM mode _ env d sn i b = CL_Except_ok (SOME y)` >>
  `CL_Expr_WScoped d x` by
    (qspecl_then [`mode`, `eager`, `env`, `fuel`, `d`, `sn`, `i`, `a`, `x`]
       mp_tac deep17_reduceProjCore_scoped >> simp []) >>
  `CL_Expr_WScoped d y` by
    (qspecl_then [`mode`, `eager`, `env`, `fuel`, `d`, `sn`, `i`, `b`, `y`]
       mp_tac deep17_reduceProjCore_scoped >> simp []) >>
  simp [deep17_defeq_shift]))
QED

(* Lean: ConLeche.defeqProjPair_shift  Verify_Deep.lean:2664 *)
Theorem CL_defeqProjPair_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_defeqProjPair_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_defeqProjPair_CheckM mode (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >> Cases_on `a` >>
  gvs [CL_Expr_shiftFrom_def, CL_Expr_WScoped_def, CL_defeqProjPair_CheckM_def] >>
  TRY (IF_CASES_TAC >> simp [CL_defeqProjPair_CheckM_def] >> NO_TAC) >>
  Cases_on `b` >>
  gvs [CL_Expr_shiftFrom_def, CL_Expr_WScoped_def, CL_defeqProjPair_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_defeqProjPair_CheckM_def] >>
  irule CL_lazyDeltaProjReduction_shift >> simp []
QED
