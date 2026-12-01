Theory CL3_Verify_Deep_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_Core CL_Verify_Shift_1 CLT_Kernel_Env
  CLT_Verify_EnvWF CLT_Verify_Shift CLT_Kernel_Name CLT_Kernel_ExprOps CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_CoreDefs_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Verify_InferIOLeaves_1 CL3_Verify_InferIOLeaves_2 CL3_Verify_Deep_1
  CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7
  CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11 CL3_Verify_Deep_12
  CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16 CL3_Verify_Deep_17
  CL3_Verify_Deep_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep19_bind_eq:
  x = y /\ (!v. y = CL_Except_ok v ==> f v = g v) ==>
  CL_Except_bind x f = CL_Except_bind y g
Proof
  Cases_on `y` >> rw [CL_Except_bind_simps]
QED

Theorem deep19_bind_map:
  !sigma x y f g.
    x = CL_Except_map sigma y /\ (!v. y = CL_Except_ok v ==> f (sigma v) = g v) ==>
    CL_Except_bind x f = CL_Except_bind y g
Proof
  rpt gen_tac >> Cases_on `y` >> rw [CL_Except_bind_simps, CL_Except_map_def]
QED

val deep19_bind_same = BETA_TAC >> match_mp_tac deep19_bind_eq >> conj_tac;
fun deep19_bind_shift sigma = BETA_TAC >> match_mp_tac (Q.ISPEC sigma deep19_bind_map) >> conj_tac;
val deep19_whnfCore_shift =
  fs [CL_ShiftClaims_def, CL_WhnfCoreShift_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def] >> metis_tac [];
val deep19_whnfCore_scope = metis_tac [CL_whnfCore_WScoped, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def];

(* Lean: ConLeche.defeqLazy_shift  Verify_Deep.lean:2886 *)
Theorem CL_defeqLazy_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_defeqLazy_CheckM mode eager (CL_pureFns mode eager env fuel) env (d + 1)
            (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_defeqLazy_CheckM mode eager (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >> simp [CL_defeqLazy_CheckM_def] >>
  deep19_bind_same >- metis_tac [CL_quickDefEq_shift] >>
  Q.X_GEN_TAC `q0` >> disch_tac >> Cases_on `q0` >> simp [] >>
  deep19_bind_same >- metis_tac [CL_propIrrel_shift] >>
  Q.X_GEN_TAC `rpi` >> disch_tac >> Cases_on `rpi` >> simp [] >>
  deep19_bind_shift `CL_Expr_shiftFrom p` >- deep19_whnfCore_shift >>
  Q.X_GEN_TAC `wa` >> disch_tac >>
  `CL_Expr_WScoped d wa` by deep19_whnfCore_scope >>
  deep19_bind_shift `CL_Expr_shiftFrom p` >- deep19_whnfCore_shift >>
  Q.X_GEN_TAC `wb` >> disch_tac >>
  `CL_Expr_WScoped d wb` by deep19_whnfCore_scope >>
  deep19_bind_same >- metis_tac [CL_quickDefEq_shift] >>
  Q.X_GEN_TAC `q1` >> disch_tac >> Cases_on `q1` >> simp [] >>
  deep19_bind_shift `CL_LazyRes_mapE (CL_Expr_shiftFrom p)`
  >- metis_tac [CL_lazyDeltaReduction_shift] >>
  Q.X_GEN_TAC `lr` >> disch_tac >> Cases_on `lr` >> simp [CL_LazyRes_mapE_def] >>
  rename1 `_ = CL_Except_ok (CL_LazyRes_unknown a1 b1)` >>
  `CL_Expr_WScoped d a1 /\ CL_Expr_WScoped d b1` by metis_tac [CL_lazyDeltaReduction_WScoped] >>
  deep19_bind_same >- metis_tac [CL_defeqProjPair_shift] >>
  Q.X_GEN_TAC `rp` >> disch_tac >> Cases_on `rp` >> simp [CL_headIsProj_shiftFrom] >>
  IF_CASES_TAC >> simp [] >- metis_tac [CL_defeqStuck_shift] >>
  deep19_bind_shift `CL_Expr_shiftFrom p` >- deep19_whnfCore_shift >>
  Q.X_GEN_TAC `a2` >> disch_tac >>
  `CL_Expr_WScoped d a2` by deep19_whnfCore_scope >>
  deep19_bind_shift `CL_Expr_shiftFrom p` >- deep19_whnfCore_shift >>
  Q.X_GEN_TAC `b2` >> disch_tac >>
  `CL_Expr_WScoped d b2` by deep19_whnfCore_scope >>
  simp [CL_Expr_shiftFrom_beq] >> IF_CASES_TAC >> simp []
  >- metis_tac [CL_defeqStuck_shift] >>
  fs [CL_ShiftClaims_def, CL_DefEqShift_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_isDefEqCore_def] >> metis_tac []
QED

(* Lean: ConLeche.defeq_step  Verify_Deep.lean:2937 *)
Theorem CL_defeq_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> CL_DefEqShift mode eager env (fuel + 1)
Proof
  simp [CL_DefEqShift_def, CL_isDefEqCore_succ, CL_defeqBody_CheckM_def,
        CL_Expr_shiftFrom_beq, CL_ctorTargetFor_shiftFrom] >>
  rpt strip_tac >> IF_CASES_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp []
  >- (BasicProvers.TOP_CASE_TAC >> simp [] >- metis_tac [CL_defeqLazy_shift] >>
      deep19_bind_shift `CL_Expr_shiftFrom p`
      >- (fs [CL_ShiftClaims_def, CL_WhnfShift_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >> metis_tac []) >>
      Q.X_GEN_TAC `w` >> disch_tac >>
      `CL_Expr_WScoped d w` by metis_tac [CL_whnf_WScoped, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
      simp [CL_ctorHeadAgainst_shiftFrom] >> BasicProvers.TOP_CASE_TAC >> simp []
      >- metis_tac [CL_defeqLazy_shift] >>
      (IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC) >> simp [] >> metis_tac [CL_defeqLazy_shift]) >>
  deep19_bind_shift `CL_Expr_shiftFrom p`
  >- (fs [CL_ShiftClaims_def, CL_WhnfShift_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >> metis_tac []) >>
  Q.X_GEN_TAC `w` >> disch_tac >>
  `CL_Expr_WScoped d w` by metis_tac [CL_whnf_WScoped, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  simp [CL_ctorHeadAgainst_shiftFrom] >> BasicProvers.TOP_CASE_TAC >> simp []
  >- metis_tac [CL_defeqLazy_shift] >>
  (IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC) >> simp [] >> metis_tac [CL_defeqLazy_shift]
QED

(* Lean: ConLeche.shiftClaims  Verify_Deep.lean:2969 *)
Theorem CL_shiftClaims:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==> (!(fuel:num). CL_ShiftClaims mode eager env fuel)
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `eager` >> Induct_on `fuel`
  >- simp [CL_ShiftClaims_def, CL_WhnfCoreShift_def, CL_WhnfShift_def,
           CL_InferShift_def, CL_DefEqShift_def, CL_InferIOShift_def,
           CL_whnfCore_zero, CL_whnf_zero, CL_inferTypeCore_zero,
           CL_isDefEqCore_zero, CL_inferTypeIO_zero, CL_Except_map_def]
  >> simp [CL_ShiftClaims_def, ADD1] >> metis_tac [GSYM ADD1,
       CL_whnfCore_step, CL_whnf_step, CL_infer_step, CL_defeq_step, CL_inferIOSlot_step]
QED

fun deep19_depth_shift slot def args =
  let val th = Q.SPEC `fuel` (UNDISCH (Q.SPECL [`mode`, `eager`, `env`] CL_shiftClaims))
      val field = List.nth (CONJUNCTS (REWRITE_RULE [CL_ShiftClaims_def] th), slot)
      val rule = REWRITE_RULE [def] field
  in mp_tac (Q.SPECL args rule) end;

Theorem deep19_shift_self_scoped:
  CL_Expr_WScoped d e ==> CL_Expr_shiftFrom d e = e
Proof
  metis_tac [CL_Expr_WScoped_fvarsBelow, CL_Expr_shiftFrom_eq_self]
QED

(* Lean: ConLeche.whnfCore_depth_succ  Verify_Deep.lean:2991 *)
Theorem CL_whnfCore_depth_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (c:bool).
       CL_Expr_WScoped d e ==>
       CL_whnfCore mode eager env fuel (d + 1) e c = CL_whnfCore mode eager env fuel d e c)
Proof
  rpt strip_tac >>
  `CL_whnfCore mode eager env fuel (d + 1) e c =
   CL_Except_map (CL_Expr_shiftFrom d) (CL_whnfCore mode eager env fuel d e c)`
    by metis_tac [CL_shiftClaims, CL_ShiftClaims_def, CL_WhnfCoreShift_def,
                  LESS_EQ_REFL, deep19_shift_self_scoped] >>
  pop_assum (SUBST1_TAC) >> Cases_on `CL_whnfCore mode eager env fuel d e c` >>
  simp [CL_Except_map_def] >>
  metis_tac [CL_whnfCore_WScoped, deep19_shift_self_scoped]
QED

(* Lean: ConLeche.whnf_depth_succ  Verify_Deep.lean:3003 *)
Theorem CL_whnf_depth_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr).
       CL_Expr_WScoped d e ==> CL_whnf mode eager env fuel (d + 1) e = CL_whnf mode eager env fuel d e)
Proof
  rpt strip_tac >>
  `CL_whnf mode eager env fuel (d + 1) e =
   CL_Except_map (CL_Expr_shiftFrom d) (CL_whnf mode eager env fuel d e)`
    by metis_tac [CL_shiftClaims, CL_ShiftClaims_def, CL_WhnfShift_def,
                  LESS_EQ_REFL, deep19_shift_self_scoped] >>
  pop_assum (SUBST1_TAC) >> Cases_on `CL_whnf mode eager env fuel d e` >>
  simp [CL_Except_map_def] >>
  metis_tac [CL_whnf_WScoped, deep19_shift_self_scoped]
QED

(* Lean: ConLeche.inferTypeCore_depth_succ  Verify_Deep.lean:3014 *)
Theorem CL_inferTypeCore_depth_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr).
       CL_Expr_WScoped d e ==>
       CL_inferTypeCore mode eager env fuel (d + 1) e = CL_inferTypeCore mode eager env fuel d e)
Proof
  rpt strip_tac >>
  `CL_inferTypeCore mode eager env fuel (d + 1) e =
   CL_Except_map (CL_Expr_shiftFrom d) (CL_inferTypeCore mode eager env fuel d e)`
    by metis_tac [CL_shiftClaims, CL_ShiftClaims_def, CL_InferShift_def,
                  LESS_EQ_REFL, deep19_shift_self_scoped] >>
  pop_assum (SUBST1_TAC) >> Cases_on `CL_inferTypeCore mode eager env fuel d e` >>
  simp [CL_Except_map_def] >>
  metis_tac [CL_inferTypeCore_WScoped, deep19_shift_self_scoped]
QED

(* Lean: ConLeche.isDefEqCore_depth_succ  Verify_Deep.lean:3026 *)
Theorem CL_isDefEqCore_depth_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_isDefEqCore mode eager env fuel (d + 1) a b = CL_isDefEqCore mode eager env fuel d a b)
Proof
  metis_tac [CL_shiftClaims, CL_ShiftClaims_def, CL_DefEqShift_def,
             LESS_EQ_REFL, deep19_shift_self_scoped]
QED

Theorem deep19_depth_le:
  !f (P : num -> bool) d1 d2.
    (!d. P d ==> P (SUC d)) /\ (!d. P d ==> f (SUC d) = f d) /\ P d1 /\ d1 <= d2 ==> f d2 = f d1
Proof
  rpt strip_tac >> drule_then (qx_choose_then `k` (SUBST1_TAC o SYM)) LESS_EQ_ADD_EXISTS >>
  `!n. P (n + d1) /\ f (n + d1) = f d1` suffices_by metis_tac [] >>
  Induct >> simp [ADD_CLAUSES] >>
  `d1 + n = n + d1` by simp [ADD_COMM] >> metis_tac []
QED

fun deep19_depth_induct args =
  qspecl_then args (match_mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) deep19_depth_le;

val deep19_scope_suc = irule CL_Expr_WScoped_mono >> qexists_tac `d` >>
                       simp [LESS_EQ_SUC_REFL];

(* Lean: ConLeche.whnfCore_depth_le  Verify_Deep.lean:3033 *)
Theorem CL_whnfCore_depth_le:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num).
       d1 <= d2 ==>
       (!(e:CL_Expr) (c:bool).
          CL_Expr_WScoped d1 e ==>
          CL_whnfCore mode eager env fuel d2 e c = CL_whnfCore mode eager env fuel d1 e c))
Proof
  rpt strip_tac >>
  deep19_depth_induct [`\x. CL_whnfCore mode eager env fuel x e c`,
                       `\x. CL_Expr_WScoped x e`, `d1`, `d2`] >>
  simp [] >> rpt strip_tac >>
  (FIRST_PROVE [deep19_scope_suc, ONCE_REWRITE_TAC [ADD1] >> irule CL_whnfCore_depth_succ >> simp []])
QED

(* Lean: ConLeche.whnf_depth_le  Verify_Deep.lean:3044 *)
Theorem CL_whnf_depth_le:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num).
       d1 <= d2 ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d1 e ==> CL_whnf mode eager env fuel d2 e = CL_whnf mode eager env fuel d1 e))
Proof
  rpt strip_tac >>
  deep19_depth_induct [`\x. CL_whnf mode eager env fuel x e`,
                       `\x. CL_Expr_WScoped x e`, `d1`, `d2`] >>
  simp [] >> rpt strip_tac >>
  (FIRST_PROVE [deep19_scope_suc, ONCE_REWRITE_TAC [ADD1] >> irule CL_whnf_depth_succ >> simp []])
QED

(* Lean: ConLeche.inferTypeCore_depth_le  Verify_Deep.lean:3055 *)
Theorem CL_inferTypeCore_depth_le:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num).
       d1 <= d2 ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d1 e ==>
          CL_inferTypeCore mode eager env fuel d2 e = CL_inferTypeCore mode eager env fuel d1 e))
Proof
  rpt strip_tac >>
  deep19_depth_induct [`\x. CL_inferTypeCore mode eager env fuel x e`,
                       `\x. CL_Expr_WScoped x e`, `d1`, `d2`] >>
  simp [] >> rpt strip_tac >>
  (FIRST_PROVE [deep19_scope_suc, ONCE_REWRITE_TAC [ADD1] >> irule CL_inferTypeCore_depth_succ >> simp []])
QED

(* Lean: ConLeche.isDefEqCore_depth_le  Verify_Deep.lean:3066 *)
Theorem CL_isDefEqCore_depth_le:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num).
       d1 <= d2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d1 a ==>
          CL_Expr_WScoped d1 b ==>
          CL_isDefEqCore mode eager env fuel d2 a b = CL_isDefEqCore mode eager env fuel d1 a b))
Proof
  rpt strip_tac >>
  deep19_depth_induct [`\x. CL_isDefEqCore mode eager env fuel x a b`,
                       `\x. CL_Expr_WScoped x a /\ CL_Expr_WScoped x b`, `d1`, `d2`] >>
  simp [] >> rpt strip_tac >>
  (FIRST_PROVE [deep19_scope_suc, ONCE_REWRITE_TAC [ADD1] >> irule CL_isDefEqCore_depth_succ >> simp []])
QED

(* Lean: ConLeche.inferTypeIO_depth_succ  Verify_Deep.lean:3079 *)
Theorem CL_inferTypeIO_depth_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr).
       CL_Expr_WScoped d e ==>
       CL_inferTypeIO mode eager env fuel (d + 1) e = CL_inferTypeIO mode eager env fuel d e)
Proof
  rpt strip_tac >>
  `CL_inferTypeIO mode eager env fuel (d + 1) e =
   CL_Except_map (CL_Expr_shiftFrom d) (CL_inferTypeIO mode eager env fuel d e)`
    by metis_tac [CL_shiftClaims, CL_ShiftClaims_def, CL_InferIOShift_def,
                  LESS_EQ_REFL, deep19_shift_self_scoped] >>
  pop_assum (SUBST1_TAC) >> Cases_on `CL_inferTypeIO mode eager env fuel d e` >>
  simp [CL_Except_map_def] >>
  metis_tac [CL_inferTypeIO_WScoped, deep19_shift_self_scoped]
QED

(* Lean: ConLeche.inferTypeIO_depth_le  Verify_Deep.lean:3091 *)
Theorem CL_inferTypeIO_depth_le:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num).
       d1 <= d2 ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d1 e ==>
          CL_inferTypeIO mode eager env fuel d2 e = CL_inferTypeIO mode eager env fuel d1 e))
Proof
  rpt strip_tac >>
  deep19_depth_induct [`\x. CL_inferTypeIO mode eager env fuel x e`,
                       `\x. CL_Expr_WScoped x e`, `d1`, `d2`] >>
  simp [] >> rpt strip_tac >>
  (FIRST_PROVE [deep19_scope_suc, ONCE_REWRITE_TAC [ADD1] >> irule CL_inferTypeIO_depth_succ >> simp []])
QED

(* Lean: ConLeche.whnfCore_depth_inv  Verify_Deep.lean:3102 *)
Theorem CL_whnfCore_depth_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num) (e:CL_Expr) (c:bool).
       CL_Expr_wscopedB d1 e ==>
       CL_Expr_wscopedB d2 e ==>
       CL_whnfCore mode eager env fuel d1 e c = CL_whnfCore mode eager env fuel d2 e c)
Proof
  metis_tac [LESS_EQ_CASES, CL_Expr_WScoped_of_wscopedB, CL_whnfCore_depth_le]
QED
