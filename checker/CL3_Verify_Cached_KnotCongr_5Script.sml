Theory CL3_Verify_Cached_KnotCongr_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Name CLT3_Kernel_Core CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_PropWhen
  CLT3_Cached_ExprOpsC CLT_Kernel_CoreDefs CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_ExprOps
  CL3_Kernel_FEnv_1 CL3_Verify_Cached_KnotCongr_1 CL3_Verify_Cached_KnotCongr_2 CL3_Verify_Cached_KnotCongr_3
  CL3_Verify_Cached_KnotCongr_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun congr_ext [] = ALL_TAC
  | congr_ext (v :: vs) =
      PURE_ONCE_REWRITE_TAC [FUN_EQ_THM] >> Q.X_GEN_TAC v >> congr_ext vs;

(* Lean: ConLeche.Cached.whnfBodyI_congr  Verify_Cached_KnotCongr.lean:527 *)
Theorem CL_Cached_whnfBodyI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfBodyI mode fe1 eager lv = CL_Cached_whnfBodyI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_whnfLoopI mode fe1 eager lv =
   CL_Cached_whnfLoopI mode fe2 eager lv` by
    (irule CL_Cached_whnfLoopI_congr >> simp []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_whnfBodyI_def] >> simp []
QED

(* Lean: ConLeche.Cached.ensureSortI_congr  Verify_Cached_KnotCongr.lean:532 *)
Theorem CL_Cached_ensureSortI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_ensureSortI mode fe1 eager lv = CL_Cached_ensureSortI mode fe2 eager lv))
Proof
  rpt strip_tac >> fs [CL_Cached_SlotsEq_def] >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_ensureSortI_def] >> simp []
QED

(* Lean: ConLeche.Cached.checkProjGuardI_congr  Verify_Cached_KnotCongr.lean:537 *)
Theorem CL_Cached_checkProjGuardI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_checkProjGuardI mode fe1 eager lv = CL_Cached_checkProjGuardI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_formerSortLoopI mode fe1 eager lv =
   CL_Cached_formerSortLoopI mode fe2 eager lv` by
    (irule CL_Cached_formerSortLoopI_congr >> simp []) >>
  `CL_Cached_constTyAtM fe1 = CL_Cached_constTyAtM fe2` by
    (irule CL_Cached_constTyAtM_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_checkGuardRowsI mode fe1 eager lv =
   CL_Cached_checkGuardRowsI mode fe2 eager lv` by (
    congr_ext [`guardSort`, `rows`] >>
    Induct_on `rows` >>
    ONCE_REWRITE_TAC [CL_Cached_checkGuardRowsI_def] >>
    simp [] >> PairCases_on `h` >> simp []) >>
  `CL_Cached_projGuardSortI mode fe1 eager lv =
   CL_Cached_projGuardSortI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_projGuardSortI_def] >>
    simp []) >>
  `CL_Cached_checkProjRowsI mode fe1 eager lv =
   CL_Cached_checkProjRowsI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_checkProjRowsI_def] >>
    simp []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_checkProjGuardI_def] >> simp []
QED

(* Lean: ConLeche.Cached.inferLamsI_congr  Verify_Cached_KnotCongr.lean:555 *)
Theorem CL_Cached_inferLamsI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferLamsI mode fe1 eager lv = CL_Cached_inferLamsI mode fe2 eager lv))
Proof
  rpt strip_tac >> fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_inferLamsLeafI mode fe1 eager lv =
   CL_Cached_inferLamsLeafI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_inferLamsLeafI_def] >> simp []) >>
  congr_ext [`io`, `d`, `fuel`] >>
  Induct_on `fuel` >> congr_ext [`t`, `k`, `fvs`, `stk`] >>
  ONCE_REWRITE_TAC [CL_Cached_inferLamsI_def] >> simp []
QED

(* Lean: ConLeche.Cached.inferPisI_congr  Verify_Cached_KnotCongr.lean:567 *)
Theorem CL_Cached_inferPisI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferPisI mode fe1 eager lv = CL_Cached_inferPisI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_inferPisLeafI mode fe1 eager lv =
   CL_Cached_inferPisLeafI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_inferPisLeafI_def] >> simp []) >>
  congr_ext [`io`, `d`, `fuel`] >>
  Induct_on `fuel` >>
  ntac 4 (PURE_ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac) >>
  ONCE_REWRITE_TAC [CL_Cached_inferPisI_def] >> simp []
QED

(* Lean: ConLeche.Cached.inferBodyI_congr  Verify_Cached_KnotCongr.lean:579 *)
Theorem CL_Cached_inferBodyI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferBodyI mode fe1 eager lv = CL_Cached_inferBodyI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `(fe1:CL_FEnv).natLit <=> (fe2:CL_FEnv).natLit` by
    (irule CL_FEnv_natLit_congr >> simp []) >>
  `(fe1:CL_FEnv).strLit <=> (fe2:CL_FEnv).strLit` by
    (irule CL_FEnv_strLit_congr >> simp []) >>
  `CL_Cached_constTyAtM fe1 =
   CL_Cached_constTyAtM fe2` by
    (irule CL_Cached_constTyAtM_congr >> simp []) >>
  `CL_Cached_inferSpineI mode fe1 eager lv =
   CL_Cached_inferSpineI mode fe2 eager lv` by
    (irule CL_Cached_inferSpineI_congr >> simp []) >>
  `CL_FEnv_findProjQ fe1 =
   CL_FEnv_findProjQ fe2` by
    (irule CL_Cached_findProjQ_congr >> simp []) >>
  `CL_Cached_checkProjGuardI mode fe1 eager lv =
   CL_Cached_checkProjGuardI mode fe2 eager lv` by
    (irule CL_Cached_checkProjGuardI_congr >> simp []) >>
  `CL_Cached_inferPisI mode fe1 eager lv =
   CL_Cached_inferPisI mode fe2 eager lv` by
    (irule CL_Cached_inferPisI_congr >> simp []) >>
  `CL_Cached_inferLamsI mode fe1 eager lv =
   CL_Cached_inferLamsI mode fe2 eager lv` by
    (irule CL_Cached_inferLamsI_congr >> simp []) >>
  `CL_Cached_ensureSortI mode fe1 eager lv =
   CL_Cached_ensureSortI mode fe2 eager lv` by
    (irule CL_Cached_ensureSortI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_inferBodyI_def] >> simp []
QED

(* Lean: ConLeche.Cached.inferBodyIOI_congr  Verify_Cached_KnotCongr.lean:589 *)
Theorem CL_Cached_inferBodyIOI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferBodyIOI mode fe1 eager lv = CL_Cached_inferBodyIOI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_inferSpineIOI mode fe1 eager lv =
   CL_Cached_inferSpineIOI mode fe2 eager lv` by
    (irule CL_Cached_inferSpineIOI_congr >> simp []) >>
  `CL_Cached_inferBodyI mode fe1 eager lv =
   CL_Cached_inferBodyI mode fe2 eager lv` by
    (irule CL_Cached_inferBodyI_congr >> simp []) >>
  `CL_Cached_ensureSortI mode fe1 eager lv =
   CL_Cached_ensureSortI mode fe2 eager lv` by
    (irule CL_Cached_ensureSortI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_inferBodyIOI_def] >> simp []
QED

(* Lean: ConLeche.Cached.quickDefEqI_congr  Verify_Cached_KnotCongr.lean:596 *)
Theorem CL_Cached_quickDefEqI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_quickDefEqI mode fe1 eager lv = CL_Cached_quickDefEqI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_defeqBindersInnerI mode fe1 eager lv =
   CL_Cached_defeqBindersInnerI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_defeqBindersInnerI_def] >> simp []) >>
  `CL_Cached_defeqDomainI mode fe1 eager lv =
   CL_Cached_defeqDomainI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_defeqDomainI_def] >> simp []) >>
  `CL_Cached_defeqBindersI mode fe1 eager lv =
   CL_Cached_defeqBindersI mode fe2 eager lv` by (
    congr_ext [`lam`, `fuel`] >>
    Induct_on `fuel` >> congr_ext [`depth`, `fvs`, `ty1`, `body1`, `ty2`, `body2`] >>
    ONCE_REWRITE_TAC [CL_Cached_defeqBindersI_def] >> simp [] >>
    Cases_on `CL_Expr_binderPairQ lam body1 body2` >> simp [] >>
    PairCases_on `x` >> simp []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_quickDefEqI_def] >> simp []
QED

(* Lean: ConLeche.Cached.lazyDeltaStepI_congr  Verify_Cached_KnotCongr.lean:616 *)
Theorem CL_Cached_lazyDeltaStepI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_lazyDeltaStepI mode fe1 eager lv = CL_Cached_lazyDeltaStepI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_unfoldableHeadC fe1 =
   CL_Cached_unfoldableHeadC fe2` by
    (irule CL_Cached_unfoldableHeadC_congr >> simp []) >>
  `CL_Cached_unfoldDefinitionI fe1 =
   CL_Cached_unfoldDefinitionI fe2` by
    (irule CL_Cached_unfoldDefinitionI_congr >> simp []) >>
  `CL_Cached_headHintC fe1 =
   CL_Cached_headHintC fe2` by
    (irule CL_Cached_headHintC_congr >> simp []) >>
  `CL_Cached_defeqSpineI mode fe1 eager lv =
   CL_Cached_defeqSpineI mode fe2 eager lv` by
    (irule CL_Cached_defeqSpineI_congr >> simp []) >>
  `CL_Cached_quickDefEqI mode fe1 eager lv =
   CL_Cached_quickDefEqI mode fe2 eager lv` by
    (irule CL_Cached_quickDefEqI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_tryUnfoldProjAppI mode fe1 eager lv =
   CL_Cached_tryUnfoldProjAppI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_tryUnfoldProjAppI_def] >> simp []) >>
  `CL_Cached_deltaQuickI mode fe1 eager lv =
   CL_Cached_deltaQuickI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_deltaQuickI_def] >> simp []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_lazyDeltaStepI_def] >> simp []
QED

(* Lean: ConLeche.Cached.lazyDeltaReductionI_congr  Verify_Cached_KnotCongr.lean:628 *)
Theorem CL_Cached_lazyDeltaReductionI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_lazyDeltaReductionI mode fe1 eager lv = CL_Cached_lazyDeltaReductionI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_reduceNatI mode fe1 eager lv =
   CL_Cached_reduceNatI mode fe2 eager lv` by
    (irule CL_Cached_reduceNatI_congr >> simp []) >>
  `CL_Cached_lazyDeltaStepI mode fe1 eager lv =
   CL_Cached_lazyDeltaStepI mode fe2 eager lv` by
    (irule CL_Cached_lazyDeltaStepI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_defeqOffsetI mode fe1 eager lv =
   CL_Cached_defeqOffsetI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_defeqOffsetI_def] >> simp []) >>
  congr_ext [`depth`, `fuel`] >>
  Induct_on `fuel` >>
  ntac 2 (PURE_ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac) >>
  ONCE_REWRITE_TAC [CL_Cached_lazyDeltaReductionI_def] >> simp []
QED

(* Lean: ConLeche.Cached.lazyDeltaProjReductionI_congr  Verify_Cached_KnotCongr.lean:640 *)
Theorem CL_Cached_lazyDeltaProjReductionI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_lazyDeltaProjReductionI mode fe1 eager lv =
            CL_Cached_lazyDeltaProjReductionI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_lazyDeltaStepI mode fe1 eager lv =
   CL_Cached_lazyDeltaStepI mode fe2 eager lv` by
    (irule CL_Cached_lazyDeltaStepI_congr >> simp []) >>
  `CL_Cached_reduceProjCoreI mode fe1 eager lv =
   CL_Cached_reduceProjCoreI mode fe2 eager lv` by
    (irule CL_Cached_reduceProjCoreI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  congr_ext [`depth`, `sn`, `i`, `fuel`] >>
  Induct_on `fuel` >>
  ntac 2 (PURE_ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac) >>
  ONCE_REWRITE_TAC [CL_Cached_lazyDeltaProjReductionI_def] >> simp []
QED

(* Lean: ConLeche.Cached.defeqStuckI_congr  Verify_Cached_KnotCongr.lean:651 *)
Theorem CL_Cached_defeqStuckI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defeqStuckI mode fe1 eager lv = CL_Cached_defeqStuckI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_stuckIrrelI mode fe1 eager lv =
   CL_Cached_stuckIrrelI mode fe2 eager lv` by
    (irule CL_Cached_stuckIrrelI_congr >> simp []) >>
  `(fe1:CL_FEnv).strLit <=> (fe2:CL_FEnv).strLit` by
    (irule CL_FEnv_strLit_congr >> simp []) >>
  `CL_Cached_defEqListI mode fe1 eager lv =
   CL_Cached_defEqListI mode fe2 eager lv` by
    (irule CL_Cached_defEqListI_congr >> simp []) >>
  `CL_Cached_etaCertI mode fe1 eager lv =
   CL_Cached_etaCertI mode fe2 eager lv` by
    (irule CL_Cached_etaCertI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_defeqStuckI_def] >> simp []
QED

(* Lean: ConLeche.Cached.defeqLazyI_congr  Verify_Cached_KnotCongr.lean:659 *)
Theorem CL_Cached_defeqLazyI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defeqLazyI mode fe1 eager lv = CL_Cached_defeqLazyI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_quickDefEqI mode fe1 eager lv =
   CL_Cached_quickDefEqI mode fe2 eager lv` by
    (irule CL_Cached_quickDefEqI_congr >> simp []) >>
  `CL_Cached_propIrrelI mode fe1 eager lv =
   CL_Cached_propIrrelI mode fe2 eager lv` by
    (irule CL_Cached_propIrrelI_congr >> simp []) >>
  `CL_Cached_lazyDeltaReductionI mode fe1 eager lv =
   CL_Cached_lazyDeltaReductionI mode fe2 eager lv` by
    (irule CL_Cached_lazyDeltaReductionI_congr >> simp []) >>
  `CL_Cached_lazyDeltaProjReductionI mode fe1 eager lv =
   CL_Cached_lazyDeltaProjReductionI mode fe2 eager lv` by
    (irule CL_Cached_lazyDeltaProjReductionI_congr >> simp []) >>
  `CL_Cached_defeqStuckI mode fe1 eager lv =
   CL_Cached_defeqStuckI mode fe2 eager lv` by
    (irule CL_Cached_defeqStuckI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  `CL_Cached_defeqProjPairI mode fe1 eager lv =
   CL_Cached_defeqProjPairI mode fe2 eager lv` by (
    PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_Cached_defeqProjPairI_def] >> simp []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_defeqLazyI_def] >> simp []
QED

(* Lean: ConLeche.Cached.defeqBodyI_congr  Verify_Cached_KnotCongr.lean:670 *)
Theorem CL_Cached_defeqBodyI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defeqBodyI mode fe1 eager lv = CL_Cached_defeqBodyI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_ctorTargetForC fe1 =
   CL_Cached_ctorTargetForC fe2` by
    (irule CL_Cached_ctorTargetForC_congr >> simp []) >>
  `CL_Cached_ctorHeadAgainstC fe1 =
   CL_Cached_ctorHeadAgainstC fe2` by
    (irule CL_Cached_ctorHeadAgainstC_congr >> simp []) >>
  `CL_Cached_defeqLazyI mode fe1 eager lv =
   CL_Cached_defeqLazyI mode fe2 eager lv` by
    (irule CL_Cached_defeqLazyI_congr >> simp []) >>
  fs [CL_Cached_SlotsEq_def] >>
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_defeqBodyI_def] >> simp []
QED
