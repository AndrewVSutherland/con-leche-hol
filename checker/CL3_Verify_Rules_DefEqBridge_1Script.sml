Theory CL3_Verify_Rules_DefEqBridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Rules_Rel
  CLT_Kernel_Expr CLT_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Kernel_Env CL_Kernel_ExprOps_1
  CLT_Kernel_Level CLT3_Kernel_Core CLT_Kernel_Basis_Names CLT_Kernel_Name CL_Kernel_Name_1 CLT_Kernel_CoreDefs
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Rules_DefEqStepInv_1 CL3_Verify_Rules_DefEqStepInv_2 CL3_Verify_Rules_DefEqStepInv_3
  CL3_Verify_Rules_DefEqStepInv_4 CL3_Verify_Rules_Defs_1 CL3_Rules_Derived_1 CL3_Rules_Derived_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.BindersRel  Verify_Rules_DefEqBridge.lean:38 *)
Definition CL_Rules_BindersRel_def:
  ((CL_Rules_BindersRel : CL_Env -> bool -> num -> CL_Expr -> CL_Expr -> bool) (env:CL_Env) T (d:num)
     (a:CL_Expr)
     (b:CL_Expr) <=>
     CL_Rules_DefEqLams env d a b) /\
  ((CL_Rules_BindersRel : CL_Env -> bool -> num -> CL_Expr -> CL_Expr -> bool) (env:CL_Env) F (d:num)
     (a:CL_Expr)
     (b:CL_Expr) <=>
     CL_Rules_DefEq env d a b)
End

(* Lean: ConLeche.Rules.binderOf_instantiateList  Verify_Rules_DefEqBridge.lean:44 *)
Theorem CL_Rules_binderOf_instantiateList:
  !(lam:bool) (t:CL_Expr) (b:CL_Expr) (fvs:CL_Expr list).
    CL_Expr_instantiateList (CL_Expr_binderOf lam t b) fvs 0 =
      CL_Expr_binderOf lam (CL_Expr_instantiateList t fvs 0) (CL_Expr_instantiateList b fvs 1)
Proof
  Cases >> simp [CL_Expr_binderOf_def, CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Rules.defeqBinders_bridge  Verify_Rules_DefEqBridge.lean:51 *)
Theorem CL_Rules_defeqBinders_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(lam:bool) (k:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (bd1:CL_Expr) (ty2:CL_Expr) (bd2:CL_Expr).
       CL_defeqBindersFueled CL_CheckMode_verified eager env fuel lam k d fvs ty1 bd1 ty2 bd2 =
         CL_Except_ok T ==>
       CL_Rules_BindersRel env lam d (CL_Expr_instantiateList (CL_Expr_binderOf lam ty1 bd1) fvs 0)
         (CL_Expr_instantiateList (CL_Expr_binderOf lam ty2 bd2) fvs 0))
Proof
  let val open_body = GSYM (SIMP_RULE (srw_ss()) []
        (Q.SPECL [‘vs’,‘e’,‘v’,‘0’] CL_Expr_instantiateList_cons))
  in
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_Rules_DefEqBridge_def, CL_Rules_InferBridge_def] >>
  rpt disch_tac >> gen_tac >> Induct >> rpt gen_tac >> disch_tac >>
  drule CL_Rules_defeqBinders_inv >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  ‘CL_Rules_DefEq env d (CL_Expr_instantiateList ty1 fvs 0)
      (CL_Expr_instantiateList ty2 fvs 0)’ by
    (drule CL_Rules_defeqDomain_inv >> strip_tac >>
     metis_tac [CL_Rules_DefEq_refl]) >>
  simp [GSYM ADD1] >> strip_tac >>
  gvs [GSYM ADD1] >>
  TRY (qpat_x_assum ‘CL_Expr_binderPairQ _ _ _ = SOME _’
    (mp_tac o MATCH_MP CL_Expr_binderPairQ_some) >> strip_tac >>
    rpt (qpat_x_assum ‘_ = CL_Expr_binderOf _ _ _’ SUBST_ALL_TAC)) >>
  simp [CL_Rules_binderOf_instantiateList] >>
  Cases_on ‘lam’ >> fs [CL_Rules_BindersRel_def, CL_Expr_binderOf_def] >>
  FIRST [
    (drule CL_Rules_defeqBindersInner_inv >> simp [] >> strip_tac >>
     FIRST [irule CL_Rules_DefEq_forallE, irule CL_Rules_DefEqLams_inner] >>
     simp [open_body] >> metis_tac []) >> NO_TAC,
    FIRST [irule CL_Rules_DefEq_forallE, irule CL_Rules_DefEqLams_outer] >>
      simp [open_body] >>
      fs [ADD1] >>
      metis_tac []]
  end
QED

(* Lean: ConLeche.Rules.quickExit_bridge  Verify_Rules_DefEqBridge.lean:102 *)
Theorem CL_Rules_quickExit_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Rules_QuickExit CL_CheckMode_verified eager env fuel d a b ==> CL_Rules_DefEq env d a b)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  simp [Once CL_Rules_QuickExit_cases] >> rpt strip_tac >> gvs [] >>
  TRY (irule CL_Rules_DefEq_refl >> NO_TAC) >>
  TRY (irule CL_Rules_DefEq_sort >> simp [] >> NO_TAC) >>
  drule_all CL_Rules_defeqBinders_bridge >>
  simp [CL_Rules_BindersRel_def, CL_Expr_binderOf_def, CL_Expr_instantiateList_nil] >>
  metis_tac [CL_Rules_DefEq_lams]
QED

(* Lean: ConLeche.Rules.quickDefEq_bridge  Verify_Rules_DefEqBridge.lean:117 *)
Theorem CL_Rules_quickDefEq_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_quickDefEqFueled CL_CheckMode_verified eager env fuel d a b = CL_Except_ok (SOME T) ==>
       CL_Rules_DefEq env d a b)
Proof
  metis_tac [CL_Rules_quickExit_bridge, CL_Rules_quickDefEq_inv]
QED

(* Lean: ConLeche.Rules.natPred?_inv  Verify_Rules_DefEqBridge.lean:123 *)
Theorem CL_Rules_natPredQ_inv:
  !(e:CL_Expr) (x:CL_Expr).
    CL_Expr_natPredQ e = SOME x ==>
    (?(n:num). e = CL_Expr_lit (CL_Literal_natVal (n + 1)) /\ x = CL_Expr_lit (CL_Literal_natVal n)) \/
    e = CL_Expr_app (CL_Expr_const CL_natSuccName []) x
Proof
  Cases >> simp [CL_Expr_natPredQ_def] >> rpt gen_tac
  >- (rename1 ‘CL_Expr_natPredQ (CL_Expr_app f a)’ >> Cases_on ‘f’ >>
      simp [CL_Expr_natPredQ_def] >>
      rename1 ‘CL_Expr_natPredQ (CL_Expr_app (CL_Expr_const c us) a)’ >>
      Cases_on ‘us’ >> simp [CL_Expr_natPredQ_def] >> rw [] >> gvs [])
  >- (rename1 ‘CL_Expr_natPredQ (CL_Expr_lit l)’ >> Cases_on ‘l’ >>
      simp [CL_Expr_natPredQ_def] >>
      rename1 ‘CL_Expr_natPredQ (CL_Expr_lit (CL_Literal_natVal n))’ >>
      Cases_on ‘n’ >> simp [CL_Expr_natPredQ_def, ADD1])
QED

(* Lean: ConLeche.Rules.isNatZero_inv  Verify_Rules_DefEqBridge.lean:140 *)
Theorem CL_Rules_isNatZero_inv:
  !(e:CL_Expr).
    CL_Expr_isNatZero e ==> e = CL_Expr_lit (CL_Literal_natVal 0) \/ e = CL_Expr_const CL_natZeroName []
Proof
  Cases >> simp [CL_Expr_isNatZero_def]
  >- (rpt gen_tac >> rename1 ‘CL_Expr_isNatZero (CL_Expr_const c us)’ >>
      Cases_on ‘us’ >> simp [CL_Expr_isNatZero_def])
  >- (rpt gen_tac >> rename1 ‘CL_Expr_isNatZero (CL_Expr_lit l)’ >> Cases_on ‘l’ >>
      simp [CL_Expr_isNatZero_def] >> rpt gen_tac >>
      rename1 ‘CL_Expr_isNatZero (CL_Expr_lit (CL_Literal_natVal n))’ >>
      Cases_on ‘n’ >> simp [CL_Expr_isNatZero_def])
QED

(* Lean: ConLeche.Rules.defeqOffset_bridge  Verify_Rules_DefEqBridge.lean:149 *)
Theorem CL_Rules_defeqOffset_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_defeqOffsetFueled mu eager env fuel d a b = CL_Except_ok (SOME T) ==> CL_Rules_DefEq env d a b)
Proof
  PURE_REWRITE_TAC [CL_Rules_DefEqBridge_def, CL_defeqOffsetFueled_def, CL_defeqOffset_CheckM_def] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> IF_CASES_TAC >> simp []
  >- (fs [] >> imp_res_tac CL_Rules_isNatZero_inv >> gvs [] >>
      metis_tac [CL_Rules_DefEq_refl, CL_Rules_DefEq_natZero, CL_Rules_DefEq_natZeroR]) >>
  IF_CASES_TAC >> simp [] >>
  Cases_on ‘CL_Expr_natPredQ a’ >> Cases_on ‘CL_Expr_natPredQ b’ >>
  simp [CL_Except_bind_ok, GSYM CL_isDefEqCore_def] >> strip_tac >>
  imp_res_tac CL_Rules_natPredQ_inv >> gvs [CL_Expr_isLit_def] >>
  metis_tac [CL_Rules_DefEq_natSucc, CL_Rules_DefEq_natSuccR, CL_Rules_DefEq_app, CL_Rules_DefEq_refl]
QED

(* Lean: ConLeche.Rules.tryUnfoldProjApp_bridge  Verify_Rules_DefEqBridge.lean:185 *)
Theorem CL_Rules_tryUnfoldProjApp_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge mu eager env fuel ==>
    (!(d:num) (e:CL_Expr) (e':CL_Expr).
       CL_tryUnfoldProjAppFueled mu eager env fuel d e = CL_Except_ok (SOME e') ==> CL_Rules_Red env d e e')
Proof
  simp [CL_Rules_WhnfCoreBridge_def, CL_tryUnfoldProjAppFueled_def,
        CL_tryUnfoldProjApp_CheckM_def, CL3_Verify_Knot_2Theory.CL_whnfCore_def] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >> rpt strip_tac >>
  gvs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Rules.StepSound  Verify_Rules_DefEqBridge.lean:205 *)
Definition CL_Rules_StepSound_def:
  ((CL_Rules_StepSound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     CL_DeltaStep_eq <=>
     CL_Rules_DefEq env d a b) /\
  ((CL_Rules_StepSound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     (CL_DeltaStep_cont a' b') <=>
     CL_Rules_Red env d a a' /\ CL_Rules_Red env d b b') /\
  ((CL_Rules_StepSound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     CL_DeltaStep_diff <=>
     T) /\
  ((CL_Rules_StepSound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_DeltaStep -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     CL_DeltaStep_unknown <=>
     T)
End

(* Lean: ConLeche.Rules.deltaQuick_bridge  Verify_Rules_DefEqBridge.lean:213 *)
Theorem CL_Rules_deltaQuick_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (x:CL_Expr) (y:CL_Expr) (r:CL_DeltaStep).
       CL_deltaQuickFueled CL_CheckMode_verified eager env fuel d x y = CL_Except_ok r ==>
       CL_Rules_Red env d a x ==>
       CL_Rules_Red env d b y ==>
       CL_Rules_StepSound env d a b r)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  simp [CL_deltaQuickFueled_def, CL_deltaQuick_CheckM_def, CL_Except_bind_ok,
        GSYM CL_quickDefEqFueled_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘CL_quickDefEqFueled _ _ _ _ _ _ _ = CL_Except_ok outcome’ >>
  Cases_on ‘outcome’ >> gvs [CL_Rules_StepSound_def] >>
  rename1 ‘CL_quickDefEqFueled _ _ _ _ _ _ _ = CL_Except_ok (SOME verdict)’ >>
  Cases_on ‘verdict’ >> gvs [CL_Rules_StepSound_def] >>
  metis_tac [CL_Rules_DefEq_redBoth, CL_Rules_quickDefEq_bridge]
QED

(* Lean: ConLeche.Rules.unfold_bridge  Verify_Rules_DefEqBridge.lean:240 *)
Theorem CL_Rules_unfold_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (a2:CL_Expr) (a3:CL_Expr).
       CL_unfoldDefinition env a = SOME a2 ==>
       CL_whnfCore mu eager env fuel d a2 T = CL_Except_ok a3 ==>
       CL_Rules_Red env d a a3)
Proof
  metis_tac [CL_Rules_WhnfCoreBridge_def, CL_Rules_Red_delta, CL_Rules_Red_trans]
QED
