Theory CL3_Verify_Rules_DefEqBridge_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Env
  CLT3_Kernel_Core CL_Kernel_Name_1 CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Basis_Names
  CLT_Kernel_Level CL3_Kernel_TypeChecker_1 CL3_Verify_Rules_Defs_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Rules_Derived_1 CL3_Rules_Derived_2 CL3_Verify_Rules_RedBridge_1
  CL3_Verify_Rules_RedBridge_2 CL3_Verify_Rules_RedBridge_3 CL3_Verify_Rules_DefEqStepInv_1
  CL3_Verify_Rules_DefEqStepInv_2 CL3_Verify_Rules_DefEqStepInv_3 CL3_Verify_Rules_DefEqStepInv_4
  CL3_Verify_Rules_Certs_1 CL3_Verify_Rules_Certs_2 CL3_Verify_Rules_DefEqBridge_1
  CL3_Verify_Rules_DefEqBridge_2 CL3_Verify_Rules_DefEqBridge_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem proj_fallback_sound:
  !eager env fuel d sn i a b.
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Except_bind
      (CL_reduceProjCoreFueled CL_CheckMode_verified eager env fuel d sn i a)
      (\oa. case oa of
          NONE => CL_isDefEqCore CL_CheckMode_verified eager env fuel d a b
        | SOME x => CL_Except_bind
            (CL_reduceProjCoreFueled CL_CheckMode_verified eager env fuel d sn i b)
            (\ob. case ob of
                NONE => CL_isDefEqCore CL_CheckMode_verified eager env fuel d a b
              | SOME y => CL_isDefEqCore CL_CheckMode_verified eager env fuel d x y)) = CL_Except_ok T ==>
    CL_Rules_DefEq env d (CL_Expr_proj sn i a) (CL_Expr_proj sn i b)
Proof
  rpt gen_tac >> ntac 2 disch_tac >>
  simp [CL_Except_bind_ok] >>
  disch_then (qx_choose_then `oa` strip_assume_tac) >>
  Cases_on `oa` >> gvs []
  >- metis_tac [CL_Rules_DefEq_proj, CL_Rules_DefEqBridge_def] >>
  qpat_x_assum `CL_Except_bind _ _ = _` mp_tac >> simp [CL_Except_bind_ok] >>
  disch_then (qx_choose_then `ob` strip_assume_tac) >>
  Cases_on `ob` >> gvs []
  >- metis_tac [CL_Rules_DefEq_proj, CL_Rules_DefEqBridge_def] >>
  metis_tac [CL_Rules_reduceProjCore_bridge, CL_Rules_DefEq_redBoth,
             CL_Rules_DefEqBridge_def]
QED

(* Lean: ConLeche.Rules.lazyDeltaProjReduction_bridge  Verify_Rules_DefEqBridge.lean:470 *)
Theorem CL_Rules_lazyDeltaProjReduction_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (sn:CL_Name) (i:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       CL_lazyDeltaProjReductionFueled CL_CheckMode_verified eager env fuel d sn i n a b = CL_Except_ok T ==>
       CL_Rules_DefEq env d (CL_Expr_proj sn i a) (CL_Expr_proj sn i b))
Proof
  rpt gen_tac >> ntac 5 disch_tac >> ntac 3 gen_tac >>
  Induct_on `n` >- simp [CL_lazyDeltaProjReductionFueled_def, CL_lazyDeltaProjReduction_CheckM_def] >>
  rpt gen_tac >>
  simp [Once CL_lazyDeltaProjReductionFueled_def, Once CL_lazyDeltaProjReduction_CheckM_def,
        GSYM CL_lazyDeltaStepFueled_def, GSYM CL_reduceProjCoreFueled_def,
        GSYM CL_isDefEqCore_def, Once CL_Except_bind_ok] >>
  disch_then (qx_choose_then `st` strip_assume_tac) >>
  drule_all CL_Rules_lazyDeltaStep_bridge >> strip_tac >>
  Cases_on `st` >> gvs [GSYM CL_lazyDeltaProjReductionFueled_def, CL_Rules_StepSound_def] >>
  metis_tac [CL_Rules_DefEq_proj, CL_Rules_DefEq_redBoth, CL_Rules_Red_projArg, proj_fallback_sound]
QED

(* Lean: ConLeche.Rules.defeqProjPair_bridge  Verify_Rules_DefEqBridge.lean:520 *)
Theorem CL_Rules_defeqProjPair_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_defeqProjPairFueled CL_CheckMode_verified eager env fuel d a b = CL_Except_ok T ==>
       CL_Rules_DefEq env d a b)
Proof
  rpt gen_tac >> ntac 5 disch_tac >> rpt gen_tac >>
  Cases_on `a` >> simp [CL_defeqProjPairFueled_def, CL_defeqProjPair_CheckM_def] >>
  Cases_on `b` >> simp [CL_defeqProjPair_CheckM_def, GSYM CL_lazyDeltaProjReductionFueled_def] >>
  rw [] >> gvs [] >> metis_tac [CL_Rules_lazyDeltaProjReduction_bridge]
QED

(* Lean: ConLeche.Rules.defeqStuck_bridge  Verify_Rules_DefEqBridge.lean:537 *)
Theorem CL_Rules_defeqStuck_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_defeqStuckFueled CL_CheckMode_verified eager env fuel d a b = CL_Except_ok T ==>
       CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >> drule CL_Rules_defeqStuck_inv >>
  simp [Once CL_Rules_DefeqStuckExit_cases] >> strip_tac
  >- metis_tac [CL_Rules_stuckIrrel_bridge]
  >- metis_tac [CL_Rules_DefEq_strLitL, CL_Rules_DefEqBridge_def]
  >- metis_tac [CL_Rules_DefEq_strLitR, CL_Rules_DefEqBridge_def]
  >- metis_tac [CL_Rules_DefEq_fvar]
  >- metis_tac [CL_Rules_DefEq_const]
  >- metis_tac [CL_Rules_DefEq_spine, CL_Rules_DefEqBridge_def, CL_Rules_defEqList_bridge]
  >- metis_tac [CL_Rules_etaCert_bridge] >>
  metis_tac [CL_Rules_etaCert_bridge, CL_Rules_DefEq_symm]
QED

Theorem bridge_redBoth_witness:
  (?x y. CL_Rules_Red env d a x /\ CL_Rules_Red env d b y /\
         CL_Rules_DefEq env d x y) ==> CL_Rules_DefEq env d a b
Proof
  strip_tac >> metis_tac [CL_Rules_DefEq_redBoth]
QED

(* Lean: ConLeche.Rules.defeqLazy_bridge  Verify_Rules_DefEqBridge.lean:553 *)
Theorem CL_Rules_defeqLazy_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_defeqLazyFueled CL_CheckMode_verified eager env fuel d a b = CL_Except_ok T ==>
       CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >> drule CL_Rules_defeqLazy_inv >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac
      (qx_choose_then `a'` (qx_choose_then `b'` (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 assume_tac assume_tac))))))
  >- metis_tac [CL_Rules_quickDefEq_bridge]
  >- metis_tac [CL_Rules_propIrrel_bridge] >>
  match_mp_tac bridge_redBoth_witness >> qexistsl_tac [`a'`, `b'`] >>
  conj_tac >- metis_tac [CL_Rules_WhnfCoreBridge_def] >>
  conj_tac >- metis_tac [CL_Rules_WhnfCoreBridge_def] >>
  qpat_x_assum `_ \/ _` (DISJ_CASES_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac
      (qx_choose_then `a1` (qx_choose_then `b1` (CONJUNCTS_THEN2 assume_tac assume_tac)))))
  >- metis_tac [CL_Rules_quickDefEq_bridge]
  >- (drule_all CL_Rules_lazyDeltaReduction_bridge >> simp [CL_Rules_LazySound_def]) >>
  `CL_Rules_Red env d a' a1 /\ CL_Rules_Red env d b' b1` by
    (drule_all CL_Rules_lazyDeltaReduction_bridge >> simp [CL_Rules_LazySound_def]) >>
  match_mp_tac bridge_redBoth_witness >> qexistsl_tac [`a1`, `b1`] >> simp [] >>
  qpat_x_assum `_ \/ _` (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac))
  >- metis_tac [CL_Rules_defeqProjPair_bridge]
  >- metis_tac [CL_Rules_defeqStuck_bridge] >>
  qpat_x_assum `?a2 b2. _` (qx_choose_then `a2` (qx_choose_then `b2` strip_assume_tac)) >>
  match_mp_tac bridge_redBoth_witness >> qexistsl_tac [`a2`, `b2`] >>
  rpt conj_tac >> metis_tac [CL_Rules_WhnfCoreBridge_def, CL_Rules_DefEqBridge_def]
QED

(* Lean: ConLeche.Rules.defeq_bridge_succ  Verify_Rules_DefEqBridge.lean:574 *)
Theorem CL_Rules_defeq_bridge_succ:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env (fuel + 1)
Proof
  rpt gen_tac >> ntac 5 disch_tac >>
  simp [CL_Rules_DefEqBridge_def, CL_isDefEqCore_succ] >> rpt strip_tac >>
  drule CL_Rules_defeqBody_inv >> strip_tac
  >- metis_tac [CL_Rules_DefEq_refl]
  >- metis_tac [CL_Rules_WhnfBridge_def, CL_Rules_DefEq_redL, CL_Rules_defeqLazy_bridge]
  >- metis_tac [CL_Rules_WhnfBridge_def, CL_Rules_DefEq_redR, CL_Rules_defeqLazy_bridge] >>
  metis_tac [CL_Rules_defeqLazy_bridge]
QED
