Theory CL3_Verify_Deep_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CL_Verify_Shift_1 CLT_Kernel_Env CLT_Verify_EnvWF
  CLT_Verify_Shift CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_ExprOps
  CLT3_Kernel_Core CLT_Kernel_Level CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_CoreIO_1
  CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreDefs_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_InferLeaves_1
  CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5
  CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2 CL3_Verify_Inductives_GenDepth_3
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferIOSlot_step  Verify_Deep.lean:2156 *)
Theorem CL_inferIOSlot_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> CL_InferIOShift mode eager env (fuel + 1)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac [CL_InferIOShift_def, CL_inferTypeIO_on] >>
  match_mp_tac (UNDISCH (UNDISCH
    (Q.SPECL [`mode`,`eager`,`env`,`fuel`] CL_inferIOCore_step))) >>
  fs [CL_ShiftClaims_def, CL_InferIOShift_def, CL_inferTypeIO_on]
QED

(* Lean: ConLeche.ctorTarget_shiftFrom  Verify_Deep.lean:2167 *)
Theorem CL_ctorTarget_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr). CL_ctorTarget env (CL_Expr_shiftFrom p e) = CL_ctorTarget env e
Proof
  rpt gen_tac >> Cases_on `CL_Expr_hasFvar e` >>
  simp [CL_ctorTarget_def, CL_Expr_hasFvar_shiftFrom, CL_Expr_shiftFrom_eq_self_of_not_hasFvar]
QED

(* Lean: ConLeche.ctorTargetFor_shiftFrom  Verify_Deep.lean:2177 *)
Theorem CL_ctorTargetFor_shiftFrom:
  !(env:CL_Env) (p:num) (eager:bool) (oo:CL_Expr) (e:CL_Expr).
    CL_ctorTargetFor env eager (CL_Expr_shiftFrom p oo) (CL_Expr_shiftFrom p e) =
      CL_ctorTargetFor env eager oo e
Proof
  simp [CL_ctorTargetFor_def, CL_Expr_hasFvar_shiftFrom, CL_ctorTarget_shiftFrom]
QED

(* Lean: ConLeche.ctorHeadAgainst_shiftFrom  Verify_Deep.lean:2183 *)
Theorem CL_ctorHeadAgainst_shiftFrom:
  !(env:CL_Env) (p:num) (c:CL_Name) (w:CL_Expr).
    CL_ctorHeadAgainst env c (CL_Expr_shiftFrom p w) = CL_ctorHeadAgainst env c w
Proof
  rpt gen_tac >> simp [CL_ctorHeadAgainst_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn w` >> simp [CL_Expr_shiftFrom_def, CL_shiftFrom_fvar] >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.DeltaStep.mapE  Verify_Deep.lean:2193 *)
Definition CL_DeltaStep_mapE_def:
  (CL_DeltaStep_mapE : (CL_Expr -> CL_Expr) -> CL_DeltaStep -> CL_DeltaStep) (sigma:CL_Expr -> CL_Expr)
    (CL_DeltaStep_cont a b) =
    CL_DeltaStep_cont (sigma a) (sigma b) /\
  (CL_DeltaStep_mapE : (CL_Expr -> CL_Expr) -> CL_DeltaStep -> CL_DeltaStep) (sigma:CL_Expr -> CL_Expr)
    CL_DeltaStep_eq =
    CL_DeltaStep_eq /\
  (CL_DeltaStep_mapE : (CL_Expr -> CL_Expr) -> CL_DeltaStep -> CL_DeltaStep) (sigma:CL_Expr -> CL_Expr)
    CL_DeltaStep_diff =
    CL_DeltaStep_diff /\
  (CL_DeltaStep_mapE : (CL_Expr -> CL_Expr) -> CL_DeltaStep -> CL_DeltaStep) (sigma:CL_Expr -> CL_Expr)
    CL_DeltaStep_unknown =
    CL_DeltaStep_unknown
End

(* Lean: ConLeche.LazyRes.mapE  Verify_Deep.lean:2200 *)
Definition CL_LazyRes_mapE_def:
  (CL_LazyRes_mapE : (CL_Expr -> CL_Expr) -> CL_LazyRes -> CL_LazyRes) (sigma:CL_Expr -> CL_Expr)
    (CL_LazyRes_verdict v) =
    CL_LazyRes_verdict v /\
  (CL_LazyRes_mapE : (CL_Expr -> CL_Expr) -> CL_LazyRes -> CL_LazyRes) (sigma:CL_Expr -> CL_Expr)
    (CL_LazyRes_unknown a b) =
    CL_LazyRes_unknown (sigma a) (sigma b)
End

(* Lean: ConLeche.headIsProj_shiftFrom  Verify_Deep.lean:2205 *)
Theorem CL_headIsProj_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_headIsProj (CL_Expr_shiftFrom p e) <=> CL_Expr_headIsProj e
Proof
  rpt gen_tac >> simp [CL_Expr_headIsProj_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def, CL_shiftFrom_fvar] >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.isNatZero_shiftFrom  Verify_Deep.lean:2211 *)
Theorem CL_isNatZero_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isNatZero (CL_Expr_shiftFrom p e) <=> CL_Expr_isNatZero e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_shiftFrom_def, CL_shiftFrom_fvar, CL_Expr_isNatZero_def] >>
  IF_CASES_TAC >> simp [CL_Expr_isNatZero_def]
QED

(* Lean: ConLeche.natPred?_shiftFrom  Verify_Deep.lean:2215 *)
Theorem CL_natPredQ_shiftFrom:
  !(p:num) (e:CL_Expr).
    CL_Expr_natPredQ (CL_Expr_shiftFrom p e) = OPTION_MAP (CL_Expr_shiftFrom p) (CL_Expr_natPredQ e)
Proof
  gen_tac >> ho_match_mp_tac CL_Expr_natPredQ_ind >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_natPredQ_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp [CL_Expr_natPredQ_def, CL_Expr_shiftFrom_def]
QED

Theorem deep15_defeq_slot[local]:
  CL_ShiftClaims mode eager env fuel /\ p <= d /\
  CL_Expr_WScoped d a /\ CL_Expr_WScoped d b ==>
  (CL_pureFns mode eager env fuel).defeq (d + 1) (CL_Expr_shiftFrom p a) (CL_Expr_shiftFrom p b) =
  (CL_pureFns mode eager env fuel).defeq d a b
Proof
  rpt strip_tac >>
  fs [CL_ShiftClaims_def, CL_DefEqShift_def, CL_isDefEqCore_def]
QED

Theorem deep15_infer_slot[local]:
  CL_ShiftClaims mode eager env fuel /\ p <= d /\ CL_Expr_WScoped d a ==>
  CL_inferTypeCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p a) =
  CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCore mode eager env fuel d a)
Proof
  rpt strip_tac >> fs [CL_ShiftClaims_def, CL_InferShift_def]
QED

(* Lean: ConLeche.defeqBindersInner_shift  Verify_Deep.lean:2237 *)
Theorem CL_defeqBindersInner_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(lam:bool) (p:num) (d:num).
       p <= d ==>
       (!(b1:CL_Expr) (b2:CL_Expr).
          CL_Expr_WScoped (d + 1) b1 ==>
          CL_Expr_WScoped (d + 1) b2 ==>
          CL_defeqBindersInner_CheckM mode (CL_pureFns mode eager env fuel) lam (d + 1)
            (CL_Expr_shiftFrom p b1)
            (CL_Expr_shiftFrom p b2) =
            CL_defeqBindersInner_CheckM mode (CL_pureFns mode eager env fuel) lam d b1 b2))
Proof
  rpt strip_tac >>
  `p <= d + 1` by decide_tac >>
  simp [CL_defeqBindersInner_CheckM_def, CL_infer_def,
        deep15_defeq_slot, deep15_infer_slot] >>
  Cases_on `(CL_pureFns mode eager env fuel).defeq (d + 1) b1 b2` >>
  simp [CL_Except_bind_def] >>
  Cases_on `b` >> simp [] >>
  Cases_on `lam /\ CL_CheckMode_verifiedChecks mode` >> simp [] >>
  Cases_on `CL_inferTypeCore mode eager env fuel (d + 1) b1` >>
  simp [CL_Except_map_def, CL_Except_bind_def] >>
  Cases_on `CL_inferTypeCore mode eager env fuel (d + 1) b2` >>
  simp [CL_Except_map_def, CL_Except_bind_def] >>
  `(CL_pureFns mode eager env fuel).defeq ((d + 1) + 1)
     (CL_Expr_shiftFrom p b) (CL_Expr_shiftFrom p b') =
   (CL_pureFns mode eager env fuel).defeq (d + 1) b b'` by
    (irule deep15_defeq_slot >> metis_tac [CL_inferTypeCore_WScoped]) >>
  fs []
QED

(* Lean: ConLeche.binderPair?_shiftFrom  Verify_Deep.lean:2258 *)
Theorem CL_binderPairQ_shiftFrom:
  !(p:num) (lam:bool) (B1:CL_Expr) (B2:CL_Expr).
    CL_Expr_binderPairQ lam (CL_Expr_shiftFrom p B1) (CL_Expr_shiftFrom p B2) =
      OPTION_MAP
        (\(q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))).
           (CL_Expr_shiftFrom p (FST q),
            (CL_Expr_shiftFrom p (FST (SND q)),
             (CL_Expr_shiftFrom p (FST (SND (SND q))), CL_Expr_shiftFrom p (SND (SND (SND q)))))))
        (CL_Expr_binderPairQ lam B1 B2)
Proof
  rpt gen_tac >> Cases_on `lam` >> Cases_on `B1` >> Cases_on `B2` >>
  simp [CL_Expr_shiftFrom_def, CL_shiftFrom_fvar, CL_Expr_binderPairQ_def] >>
  rpt IF_CASES_TAC >> simp [CL_Expr_binderPairQ_def]
QED

(* Lean: ConLeche.WScoped_binderOf  Verify_Deep.lean:2265 *)
Theorem CL_WScoped_binderOf:
  !(d:num) (lam:bool) (t:CL_Expr) (b:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_binderOf lam t b) ==> CL_Expr_WScoped d t /\ CL_Expr_WScoped d b
Proof
  rpt gen_tac >> Cases_on `lam` >> simp [CL_Expr_binderOf_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.defeqDomain_shift  Verify_Deep.lean:2270 *)
Theorem CL_defeqDomain_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr).
          (!(v:CL_Expr). MEM v fvs ==> CL_Expr_WScoped d v) ==>
          CL_Expr_WScoped d ty1 ==>
          CL_Expr_WScoped d dom2 ==>
          CL_defeqDomain_CheckM (CL_pureFns mode eager env fuel) (d + 1) (MAP (CL_Expr_shiftFrom p) fvs)
            (CL_Expr_shiftFrom p ty1)
            (CL_Expr_shiftFrom p ty2)
            (CL_Expr_shiftFrom p dom2) =
            CL_defeqDomain_CheckM (CL_pureFns mode eager env fuel) d fvs ty1 ty2 dom2))
Proof
  rpt strip_tac >> simp [CL_defeqDomain_CheckM_def, CL_Expr_shiftFrom_beq,
    GSYM CL_Expr_shiftFrom_instantiateList] >>
  IF_CASES_TAC >> simp [] >> irule deep15_defeq_slot >>
  metis_tac [CL_Expr_WScoped_instantiateList]
QED

(* Lean: ConLeche.defeqBinders_shift  Verify_Deep.lean:2283 *)
Theorem CL_defeqBinders_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(lam:bool) (k:num) (p:num) (d:num).
       p <= d ==>
       (!(fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
          (!(v:CL_Expr). MEM v fvs ==> CL_Expr_WScoped d v) ==>
          CL_Expr_WScoped d ty1 ==>
          CL_Expr_WScoped d body1 ==>
          CL_Expr_WScoped d ty2 ==>
          CL_Expr_WScoped d body2 ==>
          CL_defeqBinders_CheckM mode (CL_pureFns mode eager env fuel) lam k (d + 1)
            (MAP (CL_Expr_shiftFrom p) fvs)
            (CL_Expr_shiftFrom p ty1)
            (CL_Expr_shiftFrom p body1)
            (CL_Expr_shiftFrom p ty2)
            (CL_Expr_shiftFrom p body2) =
            CL_defeqBinders_CheckM mode (CL_pureFns mode eager env fuel) lam k d fvs ty1 body1 ty2 body2))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> Induct_on `k` >>
  rpt strip_tac >>
  `CL_Expr_WScoped d (CL_Expr_instantiateList ty2 fvs 0)` by
    (TRY conj_tac >> irule CL_Expr_WScoped_instantiateList >> simp []) >>
  `!e. MEM e (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs) ==>
       CL_Expr_WScoped (d + 1) e` by
    (simp [CL_Expr_WScoped_def, DISJ_IMP_THM, FORALL_AND_THM] >>
     rpt strip_tac >> irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp []) >>
  `CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p (CL_Expr_instantiateList ty2 fvs 0)) ::
      MAP (CL_Expr_shiftFrom p) fvs =
    MAP (CL_Expr_shiftFrom p) (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)` by
    simp [CL_ConLeche__shiftFrom_fvar_ge] >>
  `p <= d + 1` by decide_tac >>
  `CL_Expr_WScoped (d+1) body1 /\ CL_Expr_WScoped (d+1) body2` by
    (conj_tac >> irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp []) >>
  `CL_Expr_WScoped (d+1) (CL_Expr_instantiateList body1
       (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs) 0) /\
   CL_Expr_WScoped (d+1) (CL_Expr_instantiateList body2
       (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs) 0)` by
    (TRY conj_tac >> irule CL_Expr_WScoped_instantiateList >> simp []) >>
  CONV_TAC (LAND_CONV (REWR_CONV CL_defeqBinders_CheckM_def) THENC
            RAND_CONV (REWR_CONV CL_defeqBinders_CheckM_def)) >>
  simp [Excl "MAP", GSYM CL_Expr_shiftFrom_instantiateList, CL_defeqDomain_shift,
        CL_binderPairQ_shiftFrom, CL_defeqBindersInner_shift] >>
  Cases_on `CL_Expr_binderPairQ lam body1 body2` >>
  simp [Excl "MAP", GSYM CL_Expr_shiftFrom_instantiateList, CL_defeqBindersInner_shift] >>
  PairCases_on `x` >> simp [Excl "MAP"] >>
  drule_then strip_assume_tac CL_Expr_binderPairQ_some >>
  gvs [Excl "MAP", Excl "MEM"] >> imp_res_tac CL_WScoped_binderOf >>
  qpat_x_assum `!p d. _` (qspecl_then [`p`, `d + 1`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then
    [`CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs`,
     `x0`, `x1`, `x2`, `x3`] (fn th =>
       SUBGOAL_THEN (lhand (concl th)) (fn h => mp_tac (MP th h)))) >-
    (simp [CL_Expr_WScoped_def, DISJ_IMP_THM, FORALL_AND_THM] >>
     rpt strip_tac >> irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp []) >>
  simp [Excl "MAP"]
QED

val deep15_binders_nil =
  Q.SPECL [`mode`, `eager`, `env`, `fuel`] CL_defeqBinders_shift
  |> UNDISCH |> UNDISCH
  |> Q.SPECL [`lam`, `k`, `p`, `d`] |> UNDISCH
  |> Q.SPEC `[]` |> SIMP_RULE (srw_ss()) [] |> DISCH_ALL |> GEN_ALL;

(* Lean: ConLeche.quickDefEq_shift  Verify_Deep.lean:2333 *)
Theorem CL_quickDefEq_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_quickDefEq_CheckM mode (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_quickDefEq_CheckM mode (CL_pureFns mode eager env fuel) d a b))
Proof
  rpt strip_tac >> simp [CL_quickDefEq_CheckM_def, CL_Expr_shiftFrom_beq] >>
  Cases_on `a` >> Cases_on `b` >>
  fs [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_Expr_WScoped_def] >>
  simp [deep15_binders_nil]
QED

(* Lean: ConLeche.defeqOffset_shift  Verify_Deep.lean:2363 *)
Theorem CL_defeqOffset_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_defeqOffset_CheckM (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_defeqOffset_CheckM (CL_pureFns mode eager env fuel) d a b))
Proof
  rpt strip_tac >> simp [CL_defeqOffset_CheckM_def, CL_isNatZero_shiftFrom,
    CL_isLit_shiftFrom, CL_natPredQ_shiftFrom] >>
  Cases_on `CL_Expr_natPredQ a` >> Cases_on `CL_Expr_natPredQ b` >> simp [] >>
  imp_res_tac CL_natPredQ_WScoped >>
  simp [deep15_defeq_slot]
QED
