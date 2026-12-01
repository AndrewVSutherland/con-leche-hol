Theory CL3_Verify_EnvExt_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Level CL3_Kernel_CheckerBase_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3
  CL3_Verify_EnvExt_Whnf_1 CL3_Verify_EnvExt_Whnf_2 CL3_Verify_EnvExt_Whnf_3 CL3_Verify_EnvExt_Whnf_4
  CL3_Verify_EnvExt_Whnf_5 CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.DeltaRes  Verify_EnvExt.lean:25 *)
Definition CL_Verify_DeltaRes_def:
  ((CL_Verify_DeltaRes : CL_Env -> CL_DeltaStep -> bool) (env:CL_Env) (CL_DeltaStep_cont a b) <=>
     CL_Verify_Res env a /\ CL_Verify_Res env b) /\
  ((CL_Verify_DeltaRes : CL_Env -> CL_DeltaStep -> bool) (env:CL_Env) _ <=> T)
End

(* Lean: ConLeche.Verify.LazyResRes  Verify_EnvExt.lean:30 *)
Definition CL_Verify_LazyResRes_def:
  ((CL_Verify_LazyResRes : CL_Env -> CL_LazyRes -> bool) (env:CL_Env) (CL_LazyRes_unknown a b) <=>
     CL_Verify_Res env a /\ CL_Verify_Res env b) /\
  ((CL_Verify_LazyResRes : CL_Env -> CL_LazyRes -> bool) (env:CL_Env) _ <=> T)
End

(* Lean: ConLeche.Verify.res_natPred  Verify_EnvExt.lean:35 *)
Theorem CL_Verify_res_natPred:
  !(env1:CL_Env) (x:CL_Expr) (e:CL_Expr).
    CL_Verify_Res env1 e ==> CL_Expr_natPredQ e = SOME x ==> CL_Verify_Res env1 x
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_natPredQ_def]
  >- (rename1 `CL_Expr_app f a` >> Cases_on `f` >> simp [CL_Expr_natPredQ_def] >>
      rename1 `CL_Expr_const c us` >> Cases_on `us` >>
      rw [CL_Expr_natPredQ_def, CL_Verify_res_app] >> gvs [])
  >> rename1 `CL_Expr_lit lit` >> Cases_on `lit` >> simp [CL_Expr_natPredQ_def] >>
  rename1 `CL_Literal_natVal n` >> Cases_on `n` >>
  simp [CL_Expr_natPredQ_def, CL_Verify_Res_def, CL_Expr_constsResolve_def] >> rw [CL_Expr_constsResolve_def] >> gvs [CL_Expr_constsResolve_def]
QED

(* Lean: ConLeche.Verify.res_binderPair  Verify_EnvExt.lean:60 *)
Theorem CL_Verify_res_binderPair:
  !(env1:CL_Env) (lam:bool) (a:CL_Expr) (b:CL_Expr) (t1:CL_Expr) (b1:CL_Expr) (t2:CL_Expr) (b2:CL_Expr).
    CL_Verify_Res env1 a ==>
    CL_Verify_Res env1 b ==>
    CL_Expr_binderPairQ lam a b = SOME (t1, (b1, (t2, b2))) ==>
    CL_Verify_Res env1 t1 /\ CL_Verify_Res env1 b1 /\ CL_Verify_Res env1 t2 /\ CL_Verify_Res env1 b2
Proof
  rpt gen_tac >> Cases_on `lam` >> Cases_on `a` >> Cases_on `b` >>
  simp [CL_Expr_binderPairQ_def, CL_Verify_res_lam, CL_Verify_res_forall] >>
  rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Verify.defeqSpine_rel  Verify_EnvExt.lean:74 *)
Theorem CL_Verify_defeqSpine_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (CL_defeqSpine_CheckM r2 env2 d a b) (CL_defeqSpine_CheckM r1 env1 d a b))
Proof
  rpt strip_tac >> simp [CL_defeqSpine_CheckM_def] >>
  Cases_on `CL_Expr_getAppFn a` >> simp [CL_Verify_Rel_triv] >>
  Cases_on `CL_Expr_getAppFn b` >> simp [CL_Verify_Rel_triv] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  CASE_TAC >> simp [CL_Verify_Rel_triv] >>
  CASE_TAC >> simp [CL_Verify_Rel_triv] >>
  drule_then irule CL_Verify_defEqList_rel >>
  simp [MEM_REVERSE] >> metis_tac [CL_Verify_res_getAppArgs]
QED

(* Fix the intermediate result predicate of a relational bind. *)
fun envext_bind q =
  BETA_TAC >> match_mp_tac (PURE_REWRITE_RULE [AND_IMP_INTRO]
    (Q.ISPEC q (Q.GEN `Q` (SPEC_ALL CL_Verify_Rel_bind)))) >> BETA_TAC;

(* Lean: ConLeche.Verify.defeqBindersInner_rel  Verify_EnvExt.lean:94 *)
Theorem CL_Verify_defeqBindersInner_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode) (lam:bool) (b1:CL_Expr) (b2:CL_Expr).
       CL_Verify_Res env1 b1 ==>
       CL_Verify_Res env1 b2 ==>
       CL_Verify_Rel CL_Verify_TT (CL_defeqBindersInner_CheckM mode r2 lam d b1 b2)
         (CL_defeqBindersInner_CheckM mode r1 lam d b1 b2))
Proof
  rpt strip_tac >> simp [CL_defeqBindersInner_CheckM_def] >>
  envext_bind `CL_Verify_TT` >> conj_tac
  >- metis_tac [CL_Verify_KR_def]
  >> simp [CL_Verify_TT_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  envext_bind `CL_Verify_Res env1` >> conj_tac
  >- metis_tac [CL_Verify_KR_def]
  >> rpt strip_tac >>
  envext_bind `CL_Verify_Res env1` >> conj_tac
  >- metis_tac [CL_Verify_KR_def]
  >> rpt strip_tac >> envext_bind `CL_Verify_TT` >>
  simp [CL_Verify_TT_def, CL_Verify_Rel_triv] >> metis_tac [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.defeqDomain_rel  Verify_EnvExt.lean:106 *)
Theorem CL_Verify_defeqDomain_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr).
       (!(v:CL_Expr). MEM v fvs ==> CL_Verify_Res env1 v) ==>
       CL_Verify_Res env1 ty1 ==>
       CL_Verify_Res env1 dom2 ==>
       CL_Verify_Rel CL_Verify_TT (CL_defeqDomain_CheckM r2 d fvs ty1 ty2 dom2)
         (CL_defeqDomain_CheckM r1 d fvs ty1 ty2 dom2))
Proof
  rpt strip_tac >> simp [CL_defeqDomain_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  metis_tac [CL_Verify_KR_def, CL_Verify_res_instantiateList]
QED

(* Lean: ConLeche.Verify.defeqBinders_rel  Verify_EnvExt.lean:113 *)
Theorem CL_Verify_defeqBinders_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(mode:CL_CheckMode) (lam:bool) (fuel:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       (!(v:CL_Expr). MEM v fvs ==> CL_Verify_Res env1 v) ==>
       CL_Verify_Res env1 ty1 ==>
       CL_Verify_Res env1 body1 ==>
       CL_Verify_Res env1 ty2 ==>
       CL_Verify_Res env1 body2 ==>
       CL_Verify_Rel CL_Verify_TT (CL_defeqBinders_CheckM mode r2 lam fuel d fvs ty1 body1 ty2 body2)
         (CL_defeqBinders_CheckM mode r1 lam fuel d fvs ty1 body1 ty2 body2))
Proof
  rpt gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on `fuel` >>
  (rpt strip_tac >> ONCE_REWRITE_TAC [CL_defeqBinders_CheckM_def] >> simp [] >>
   `CL_Verify_Res env1 (CL_Expr_instantiateList ty2 fvs 0)` by
     (irule CL_Verify_res_instantiateList >> fs []) >>
   envext_bind `CL_Verify_TT` >> conj_tac
   >- (drule_then irule CL_Verify_defeqDomain_rel >> fs [])
   >> simp [CL_Verify_TT_def] >> rpt strip_tac >>
   IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
   `!v. MEM v (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0)::fvs) ==> CL_Verify_Res env1 v` by
     (rw [MEM] >> fs [CL_Verify_res_fvar]))
  >- (drule_then irule CL_Verify_defeqBindersInner_rel >>
      rpt conj_tac >> irule CL_Verify_res_instantiateList >> fs [] >> first_assum ACCEPT_TAC)
  >> Cases_on `CL_Expr_binderPairQ lam body1 body2` >> gvs []
  >- (drule_then irule CL_Verify_defeqBindersInner_rel >>
      rpt conj_tac >> irule CL_Verify_res_instantiateList >> fs [] >> first_assum ACCEPT_TAC)
  >> PairCases_on `x` >> gvs [] >>
  first_x_assum irule >> fs [] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> metis_tac [CL_Verify_res_binderPair]
QED

(* Lean: ConLeche.Verify.quickDefEq_rel  Verify_EnvExt.lean:142 *)
Theorem CL_Verify_quickDefEq_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (CL_quickDefEq_CheckM mode r2 d a b) (CL_quickDefEq_CheckM mode r1 d a b))
Proof
  rpt strip_tac >> simp [CL_quickDefEq_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  Cases_on `a` >> simp [CL_Verify_Rel_triv] >>
  Cases_on `b` >> gvs [CL_Verify_Rel_triv, CL_Verify_res_lam, CL_Verify_res_forall] >>
  envext_bind `CL_Verify_TT` >> simp [CL_Verify_Rel_triv, CL_Verify_TT_def] >>
  drule_then irule CL_Verify_defeqBinders_rel >> simp []
QED

(* Lean: ConLeche.Verify.defeqOffset_rel  Verify_EnvExt.lean:156 *)
Theorem CL_Verify_defeqOffset_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (CL_defeqOffset_CheckM r2 d a b) (CL_defeqOffset_CheckM r1 d a b))
Proof
  rpt strip_tac >> simp [CL_defeqOffset_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
  Cases_on `CL_Expr_natPredQ a` >> simp [CL_Verify_Rel_triv] >>
  Cases_on `CL_Expr_natPredQ b` >> simp [CL_Verify_Rel_triv] >>
  envext_bind `CL_Verify_TT` >> simp [CL_Verify_Rel_triv, CL_Verify_TT_def] >>
  metis_tac [CL_Verify_KR_def, CL_Verify_res_natPred]
QED

(* Lean: ConLeche.Verify.tryUnfoldProjApp_rel  Verify_EnvExt.lean:168 *)
Theorem CL_Verify_tryUnfoldProjApp_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_Verify_Rel (CL_Verify_ResO env1) (CL_tryUnfoldProjApp_CheckM r2 d e)
         (CL_tryUnfoldProjApp_CheckM r1 d e))
Proof
  rpt strip_tac >> simp [CL_tryUnfoldProjApp_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_ok, CL_Verify_ResO_def] >>
  envext_bind `CL_Verify_Res env1` >> conj_tac
  >- metis_tac [CL_Verify_KR_def]
  >> rpt strip_tac >> IF_CASES_TAC >> fs [CL_Verify_Rel_ok, CL_Verify_ResO_def]
QED

(* Lean: ConLeche.Verify.deltaQuick_rel  Verify_EnvExt.lean:176 *)
Theorem CL_Verify_deltaQuick_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel (CL_Verify_DeltaRes env1) (CL_deltaQuick_CheckM mode r2 d a b)
         (CL_deltaQuick_CheckM mode r1 d a b))
Proof
  rpt strip_tac >> simp [CL_deltaQuick_CheckM_def] >>
  envext_bind `CL_Verify_TT` >> conj_tac
  >- metis_tac [CL_Verify_quickDefEq_rel]
  >> simp [CL_Verify_TT_def] >>
  Cases >> fs [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def] >>
  Cases_on `x` >> simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def]
QED

(* Lean: ConLeche.Verify.deltaLeft_rel  Verify_EnvExt.lean:187 *)
Theorem CL_Verify_deltaLeft_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel (CL_Verify_DeltaRes env1)
            (case CL_unfoldDefinition env2 a of
               SOME (a2:CL_Expr) =>
                   CL_Except_bind (r2.whnfCore T d a2) (\(a3:CL_Expr). CL_deltaQuick_CheckM mode r2 d a3 b)
             | NONE => CL_Except_ok CL_DeltaStep_unknown)
            (case CL_unfoldDefinition env1 a of
               SOME (a2:CL_Expr) =>
                   CL_Except_bind (r1.whnfCore T d a2) (\(a3:CL_Expr). CL_deltaQuick_CheckM mode r1 d a3 b)
             | NONE => CL_Except_ok CL_DeltaStep_unknown)))
Proof
  rpt strip_tac >>
  `CL_unfoldDefinition env2 a = CL_unfoldDefinition env1 a` by
    metis_tac [CL_Verify_unfoldDefinition_ext] >>
  PURE_ASM_REWRITE_TAC [] >> Cases_on `CL_unfoldDefinition env1 a` >>
  simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def] >>
  envext_bind `CL_Verify_Res env1` >> conj_tac
  >- metis_tac [CL_Verify_KR_def, CL_Verify_res_unfoldDefinition]
  >> metis_tac [CL_Verify_deltaQuick_rel]
QED

(* Lean: ConLeche.Verify.deltaRight_rel  Verify_EnvExt.lean:207 *)
Theorem CL_Verify_deltaRight_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel (CL_Verify_DeltaRes env1)
            (case CL_unfoldDefinition env2 b of
               SOME (b2:CL_Expr) =>
                   CL_Except_bind (r2.whnfCore T d b2) (\(b3:CL_Expr). CL_deltaQuick_CheckM mode r2 d a b3)
             | NONE => CL_Except_ok CL_DeltaStep_unknown)
            (case CL_unfoldDefinition env1 b of
               SOME (b2:CL_Expr) =>
                   CL_Except_bind (r1.whnfCore T d b2) (\(b3:CL_Expr). CL_deltaQuick_CheckM mode r1 d a b3)
             | NONE => CL_Except_ok CL_DeltaStep_unknown)))
Proof
  rpt strip_tac >>
  `CL_unfoldDefinition env2 b = CL_unfoldDefinition env1 b` by
    metis_tac [CL_Verify_unfoldDefinition_ext] >>
  PURE_ASM_REWRITE_TAC [] >> Cases_on `CL_unfoldDefinition env1 b` >>
  simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def] >>
  envext_bind `CL_Verify_Res env1` >> conj_tac
  >- metis_tac [CL_Verify_KR_def, CL_Verify_res_unfoldDefinition]
  >> metis_tac [CL_Verify_deltaQuick_rel]
QED

(* Lean: ConLeche.Verify.lazyDeltaStep_rel  Verify_EnvExt.lean:226 *)
Theorem CL_Verify_lazyDeltaStep_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel (CL_Verify_DeltaRes env1) (CL_lazyDeltaStep_CheckM mode r2 env2 d a b)
            (CL_lazyDeltaStep_CheckM mode r1 env1 d a b)))
Proof
  rpt strip_tac >> simp [CL_lazyDeltaStep_CheckM_def] >>
  `CL_unfoldableHead env2 a = CL_unfoldableHead env1 a /\
   CL_unfoldableHead env2 b = CL_unfoldableHead env1 b /\
   CL_headHint env2 a = CL_headHint env1 a /\
   CL_headHint env2 b = CL_headHint env1 b` by
    metis_tac [CL_Verify_unfoldableHead_ext, CL_Verify_headHint_ext] >>
  PURE_ASM_REWRITE_TAC [] >>
  Cases_on `CL_unfoldableHead env1 a` >> Cases_on `CL_unfoldableHead env1 b` >>
  simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def]
  >- (IF_CASES_TAC >> simp []
      >- metis_tac [CL_Verify_deltaLeft_rel]
      >> IF_CASES_TAC >> simp []
      >- metis_tac [CL_Verify_deltaRight_rel]
      >> envext_bind `CL_Verify_TT` >> conj_tac
      >- (IF_CASES_TAC >> simp [CL_Verify_Rel_triv] >>
          metis_tac [CL_Verify_defeqSpine_rel])
      >> simp [CL_Verify_TT_def] >> rpt strip_tac >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def] >>
      `CL_unfoldDefinition env2 a = CL_unfoldDefinition env1 a /\
       CL_unfoldDefinition env2 b = CL_unfoldDefinition env1 b` by
        metis_tac [CL_Verify_unfoldDefinition_ext] >>
      PURE_ASM_REWRITE_TAC [] >>
      Cases_on `CL_unfoldDefinition env1 a` >> Cases_on `CL_unfoldDefinition env1 b` >>
      simp [CL_Verify_Rel_ok, CL_Verify_DeltaRes_def] >>
      envext_bind `CL_Verify_Res env1` >> conj_tac
      >- metis_tac [CL_Verify_KR_def, CL_Verify_res_unfoldDefinition]
      >> rpt strip_tac >> envext_bind `CL_Verify_Res env1` >> conj_tac
      >- metis_tac [CL_Verify_KR_def, CL_Verify_res_unfoldDefinition]
      >> metis_tac [CL_Verify_deltaQuick_rel])
  >- (envext_bind `CL_Verify_ResO env1` >> conj_tac
      >- metis_tac [CL_Verify_tryUnfoldProjApp_rel]
      >> gen_tac >> rename1 `CL_Verify_ResO env1 oo ==> _` >>
      Cases_on `oo` >> simp [CL_Verify_ResO_def]
      >- metis_tac [CL_Verify_deltaLeft_rel]
      >> metis_tac [CL_Verify_deltaQuick_rel])
  >> envext_bind `CL_Verify_ResO env1` >> conj_tac
  >- metis_tac [CL_Verify_tryUnfoldProjApp_rel]
  >> gen_tac >> rename1 `CL_Verify_ResO env1 oo ==> _` >>
  Cases_on `oo` >> simp [CL_Verify_ResO_def]
  >- metis_tac [CL_Verify_deltaRight_rel]
  >> metis_tac [CL_Verify_deltaQuick_rel]
QED
