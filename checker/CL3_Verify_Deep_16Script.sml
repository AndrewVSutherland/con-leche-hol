Theory CL3_Verify_Deep_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL3_Verify_Knot_2
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CL_Verify_Shift_1 CLT_Kernel_Env CLT3_Kernel_Core
  CLT_Verify_Shift CLT_Verify_EnvWF CL_Verify_InferLemmas_2 CLT_Kernel_CoreDefs CL3_Kernel_TypeChecker_1
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_CoreDefs_1
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep16_whnf_shift[local]:
  CL_ShiftClaims mode eager env fuel /\ p <= d /\ CL_Expr_WScoped d e ==>
  (CL_pureFns mode eager env fuel).whnfCore c (d + 1) (CL_Expr_shiftFrom p e) =
    CL_Except_map (CL_Expr_shiftFrom p) ((CL_pureFns mode eager env fuel).whnfCore c d e)
Proof
  simp [CL_ShiftClaims_def, CL_WhnfCoreShift_def, GSYM CL_whnfCore_def]
QED

Theorem deep16_whnf_scope[local]:
  CL_EnvWF env /\ (CL_pureFns mode eager env fuel).whnfCore c d e = CL_Except_ok e' /\
  CL_Expr_WScoped d e ==> CL_Expr_WScoped d e'
Proof
  metis_tac [CL_whnfCore_WScoped, CL_whnfCore_def]
QED

Theorem deep16_map_ok[local]:
  CL_Except_map f (CL_Except_ok a) = CL_Except_ok (f a)
Proof
  simp [CL_Except_map_def]
QED

Theorem deep16_map_error[local]:
  CL_Except_map f (CL_Except_error e) = CL_Except_error e
Proof
  simp [CL_Except_map_def]
QED

(* Lean: ConLeche.tryUnfoldProjApp_shift  Verify_Deep.lean:2382 *)
Theorem CL_tryUnfoldProjApp_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
              (CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel) d e)))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_headIsProj e` >>
  simp [CL_tryUnfoldProjApp_CheckM_def, CL_headIsProj_shiftFrom,
        deep16_whnf_shift, deep16_map_ok] >>
  Cases_on `(CL_pureFns mode eager env fuel).whnfCore F d e` >>
  simp [CL_Except_bind_simps, CL_Except_map_def, CL_Expr_shiftFrom_beq] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.deltaQuick_shift  Verify_Deep.lean:2396 *)
Theorem CL_deltaQuick_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_Except_map (CL_DeltaStep_mapE (CL_Expr_shiftFrom p))
              (CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) d a b)))
Proof
  rpt strip_tac >> simp [CL_deltaQuick_CheckM_def, CL_quickDefEq_shift] >>
  Cases_on `CL_quickDefEq_CheckM mode (CL_pureFns mode eager env fuel) d a b` >>
  simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs [deep16_map_ok, CL_DeltaStep_mapE_def])
QED

(* Lean: ConLeche.lazyDeltaStep_WScoped  Verify_Deep.lean:2410 *)
Theorem CL_lazyDeltaStep_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (a':CL_Expr) (b':CL_Expr).
       CL_lazyDeltaStep_CheckM mode (CL_pureFns mode eager env fuel) env d a b =
         CL_Except_ok (CL_DeltaStep_cont a' b') ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d a' /\ CL_Expr_WScoped d b')
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`, `fuel`, `d`, `CL_Expr_WScoped d`]
    CL_lazyDeltaStep_pres) >>
  simp [CL_lazyDeltaStepFueled_def] >>
  impl_tac >- metis_tac [CL_unfoldDefinition_WScoped] >>
  impl_tac >- metis_tac [CL_whnfCore_WScoped] >>
  disch_then (qspecl_then [`a`, `b`, `a'`, `b'`] ACCEPT_TAC)
QED

(* Lean: ConLeche.lazyDeltaReduction_WScoped  Verify_Deep.lean:2417 *)
Theorem CL_lazyDeltaReduction_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    (!(d:num) (n:num) (a:CL_Expr) (b:CL_Expr) (a1:CL_Expr) (b1:CL_Expr).
       CL_lazyDeltaReduction_CheckM mode eager (CL_pureFns mode eager env fuel) env d n a b =
         CL_Except_ok (CL_LazyRes_unknown a1 b1) ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d a1 /\ CL_Expr_WScoped d b1)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`, `fuel`, `d`, `CL_Expr_WScoped d`]
    CL_lazyDeltaReduction_pres) >>
  simp [CL_lazyDeltaReductionFueled_def] >>
  impl_tac >- metis_tac [CL_unfoldDefinition_WScoped] >>
  impl_tac >- metis_tac [CL_whnfCore_WScoped] >>
  disch_then (qspecl_then [`n`, `a`, `b`, `a1`, `b1`] ACCEPT_TAC)
QED

(* Lean: ConLeche.unfoldQuickL_shift  Verify_Deep.lean:2425 *)
Theorem CL_unfoldQuickL_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          (case CL_unfoldDefinition env (CL_Expr_shiftFrom p a) of
             SOME (a2:CL_Expr) =>
                 CL_Except_bind ((CL_pureFns mode eager env fuel).whnfCore T (d + 1) a2) (\(a3:CL_Expr).
                 CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) (d + 1) a3
                   (CL_Expr_shiftFrom p b))
           | NONE => CL_Except_ok CL_DeltaStep_unknown) =
            CL_Except_map (CL_DeltaStep_mapE (CL_Expr_shiftFrom p))
              (case CL_unfoldDefinition env a of
                 SOME (a2:CL_Expr) =>
                     CL_Except_bind ((CL_pureFns mode eager env fuel).whnfCore T d a2) (\(a3:CL_Expr).
                     CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) d a3 b)
               | NONE => CL_Except_ok CL_DeltaStep_unknown)))
Proof
  rpt strip_tac >> simp [CL_unfoldDefinition_shiftFrom] >>
  Cases_on `CL_unfoldDefinition env a` >> simp [deep16_map_ok, CL_DeltaStep_mapE_def] >>
  rename1 `CL_Except_bind ((CL_pureFns _ _ _ _).whnfCore T _ (CL_Expr_shiftFrom _ u)) _` >>
  `CL_Expr_WScoped d u` by metis_tac [CL_unfoldDefinition_WScoped] >>
  simp [deep16_whnf_shift] >>
  Cases_on `(CL_pureFns mode eager env fuel).whnfCore T d u` >>
  simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
  rename1 `CL_deltaQuick_CheckM _ _ (d + 1) (CL_Expr_shiftFrom p v) _` >>
  `CL_Expr_WScoped d v` by metis_tac [deep16_whnf_scope] >>
  simp [CL_deltaQuick_shift]
QED

(* Lean: ConLeche.unfoldQuickR_shift  Verify_Deep.lean:2450 *)
Theorem CL_unfoldQuickR_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          (case CL_unfoldDefinition env (CL_Expr_shiftFrom p b) of
             SOME (b2:CL_Expr) =>
                 CL_Except_bind ((CL_pureFns mode eager env fuel).whnfCore T (d + 1) b2) (\(b3:CL_Expr).
                 CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p a)
                   b3)
           | NONE => CL_Except_ok CL_DeltaStep_unknown) =
            CL_Except_map (CL_DeltaStep_mapE (CL_Expr_shiftFrom p))
              (case CL_unfoldDefinition env b of
                 SOME (b2:CL_Expr) =>
                     CL_Except_bind ((CL_pureFns mode eager env fuel).whnfCore T d b2) (\(b3:CL_Expr).
                     CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel) d a b3)
               | NONE => CL_Except_ok CL_DeltaStep_unknown)))
Proof
  rpt strip_tac >> simp [CL_unfoldDefinition_shiftFrom] >>
  Cases_on `CL_unfoldDefinition env b` >> simp [deep16_map_ok, CL_DeltaStep_mapE_def] >>
  rename1 `CL_Except_bind ((CL_pureFns _ _ _ _).whnfCore T _ (CL_Expr_shiftFrom _ u)) _` >>
  `CL_Expr_WScoped d u` by metis_tac [CL_unfoldDefinition_WScoped] >>
  simp [deep16_whnf_shift] >>
  Cases_on `(CL_pureFns mode eager env fuel).whnfCore T d u` >>
  simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
  rename1 `CL_deltaQuick_CheckM _ _ (d + 1) _ (CL_Expr_shiftFrom p v)` >>
  `CL_Expr_WScoped d v` by metis_tac [deep16_whnf_scope] >>
  simp [CL_deltaQuick_shift]
QED

Theorem deep16_try_scope[local]:
  CL_EnvWF env /\ CL_Expr_WScoped d e /\
  CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel) d e =
    CL_Except_ok (SOME v) ==> CL_Expr_WScoped d v
Proof
  Cases_on `CL_Expr_headIsProj e` >>
  simp [CL_tryUnfoldProjApp_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  IF_CASES_TAC >> simp [] >> metis_tac [deep16_whnf_scope]
QED

(* Lean: ConLeche.lazyDeltaStep_shift  Verify_Deep.lean:2473 *)
Theorem CL_lazyDeltaStep_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_lazyDeltaStep_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_Except_map (CL_DeltaStep_mapE (CL_Expr_shiftFrom p))
              (CL_lazyDeltaStep_CheckM mode (CL_pureFns mode eager env fuel) env d a b)))
Proof
  rpt strip_tac >>
  Cases_on `CL_unfoldableHead env a` >> Cases_on `CL_unfoldableHead env b` >>
  simp [CL_lazyDeltaStep_CheckM_def, CL_unfoldableHead_shiftFrom,
        CL_headHint_shiftFrom, CL_sameConstHeads_shiftFrom,
        deep16_map_ok, CL_DeltaStep_mapE_def] >| [
    Cases_on `CL_ReducibilityHint_lt (CL_headHint env b) (CL_headHint env a)` >>
    simp [CL_unfoldQuickL_shift] >>
    Cases_on `CL_ReducibilityHint_lt (CL_headHint env a) (CL_headHint env b)` >>
    simp [CL_unfoldQuickR_shift] >>
    simp [CL_defeqSpine_shift] >>
    Cases_on `if CL_ReducibilityHint_sameRegular (CL_headHint env a) (CL_headHint env b) /\
      CL_sameConstHeads a b then CL_defeqSpine_CheckM (CL_pureFns mode eager env fuel) env d a b
      else CL_Except_ok F` >>
    simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error, CL_DeltaStep_mapE_def] >>
    IF_CASES_TAC >> simp [deep16_map_ok, CL_DeltaStep_mapE_def] >>
    simp [CL_unfoldDefinition_shiftFrom] >>
    Cases_on `CL_unfoldDefinition env a` >> Cases_on `CL_unfoldDefinition env b` >>
    simp [deep16_map_ok, CL_DeltaStep_mapE_def] >>
    rename1 `CL_Except_bind ((CL_pureFns _ _ _ _).whnfCore T _ (CL_Expr_shiftFrom _ u)) _` >>
    `CL_Expr_WScoped d u` by metis_tac [CL_unfoldDefinition_WScoped] >>
    simp [deep16_whnf_shift] >>
    Cases_on `(CL_pureFns mode eager env fuel).whnfCore T d u` >>
    simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
    rename1 `CL_Except_bind ((CL_pureFns _ _ _ _).whnfCore T _ (CL_Expr_shiftFrom _ v)) _` >>
    `CL_Expr_WScoped d v` by metis_tac [CL_unfoldDefinition_WScoped] >>
    simp [deep16_whnf_shift] >>
    Cases_on `(CL_pureFns mode eager env fuel).whnfCore T d v` >>
    simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
    rename1 `CL_deltaQuick_CheckM _ _ (d + 1) (CL_Expr_shiftFrom p u1) (CL_Expr_shiftFrom p v1)` >>
    `CL_Expr_WScoped d u1 /\ CL_Expr_WScoped d v1` by metis_tac [deep16_whnf_scope] >>
    simp [CL_deltaQuick_shift],
    simp [CL_tryUnfoldProjApp_shift] >>
    Cases_on `CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel) d b` >>
    simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
    rename1 `OPTION_MAP (CL_Expr_shiftFrom p) opt` >>
    Cases_on `opt` >> simp [CL_unfoldQuickL_shift] >>
    rename1 `CL_deltaQuick_CheckM _ _ (d + 1) _ (CL_Expr_shiftFrom p v)` >>
    `CL_Expr_WScoped d v` by metis_tac [deep16_try_scope] >>
    simp [CL_deltaQuick_shift],
    simp [CL_tryUnfoldProjApp_shift] >>
    Cases_on `CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel) d a` >>
    simp [CL_Except_bind_simps, deep16_map_ok, deep16_map_error] >>
    rename1 `OPTION_MAP (CL_Expr_shiftFrom p) opt` >>
    Cases_on `opt` >> simp [CL_unfoldQuickR_shift] >>
    rename1 `CL_deltaQuick_CheckM _ _ (d + 1) (CL_Expr_shiftFrom p v) _` >>
    `CL_Expr_WScoped d v` by metis_tac [deep16_try_scope] >>
    simp [CL_deltaQuick_shift]
  ]
QED
