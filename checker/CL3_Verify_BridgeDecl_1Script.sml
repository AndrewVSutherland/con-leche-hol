Theory CL3_Verify_BridgeDecl_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs
  CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT3_Kernel_Name CLT_Kernel_CoreDefs
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level CL_Kernel_ExprOps_1 CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_Core CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_TypeChecker_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Checker_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_SumInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.fueledOpsM  Verify_BridgeDecl.lean:29 *)
Definition CL_fueledOpsM_def:
  (CL_fueledOpsM : CL_CheckMode -> CL_CheckerOps_FueledM) (mode:CL_CheckMode) =
    <| inferType := (\(env:CL_Env) (d:num) (e:CL_Expr) (FF:num). CL_inferTypeCore mode F env FF d e) ;
       isDefEq := (\(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num). CL_isDefEqCore mode F env FF d a b) ;
       ensureSort := (\(env:CL_Env) (d:num) (e:CL_Expr) (FF:num). CL_ensureSortCore mode F env FF d e) ;
       whnf := (\(env:CL_Env) (d:num) (e:CL_Expr) (FF:num). CL_whnf mode F env FF d e) |>
End

Theorem bridge_if_apply:
  (if c then f else g) x = (if c then f x else g x)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.checkConstantVal_datF  Verify_BridgeDecl.lean:68 *)
Theorem CL_checkConstantVal_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_FueledM (CL_fueledOpsM mode) env cv a b c FF =
      CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c
Proof
  simp [CL_checkConstantVal_FueledM_def, CL_checkConstantVal_CheckM_def,
        CL_fueledOpsM_def, CL_fueledOps_def, bridge_if_apply,
        CL_FueledM_bind_def, CL_FueledM_throw_def, CL_FueledM_pure_def,
        CL_Except_bind_simps]
QED

(* Lean: ConLeche.fueledOpsM_isDefEq_atF  Verify_BridgeDecl.lean:74 *)
Theorem CL_fueledOpsM_isDefEq_atF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    (CL_fueledOpsM mode).isDefEq env d a b FF = (CL_fueledOps mode FF).isDefEq env d a b
Proof
  simp [CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.unwrapOr_atF  Verify_BridgeDecl.lean:79 *)
Theorem CL_unwrapOr_atF:
  !(oo:'alpha option) (e:CL_CheckError) (FF:num). CL_unwrapOr_FueledM oo e FF = CL_unwrapOr_CheckM oo e
Proof
  Cases_on `oo` >>
  simp [CL_unwrapOr_FueledM_def, CL_unwrapOr_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.fueledOpsM_inferType_atF  Verify_BridgeDecl.lean:84 *)
Theorem CL_fueledOpsM_inferType_atF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (FF:num).
    (CL_fueledOpsM mode).inferType env d a FF = (CL_fueledOps mode FF).inferType env d a
Proof
  simp [CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.installBasisDecl_datF  Verify_BridgeDecl.lean:89 *)
Theorem CL_installBasisDecl_datF:
  !(env:CL_Env) (ci:CL_ConstantInfo) (FF:num).
    CL_installBasisDecl_FueledM env ci FF = CL_installBasisDecl_CheckM env ci
Proof
  simp [CL_installBasisDecl_FueledM_def, CL_installBasisDecl_CheckM_def,
        bridge_if_apply, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def]
QED

(* Lean: ConLeche.fueledOpsM_ensureSort_atF  Verify_BridgeDecl.lean:97 *)
Theorem CL_fueledOpsM_ensureSort_atF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (FF:num).
    (CL_fueledOpsM mode).ensureSort env d a FF = (CL_fueledOps mode FF).ensureSort env d a
Proof
  simp [CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.checkStructDomsAt_datF  Verify_BridgeDecl.lean:102 *)
Theorem CL_checkStructDomsAt_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (FF:num) (j:num).
    CL_checkStructDomsAt_FueledM (CL_fueledOpsM mode) env off fvs doms j FF =
      CL_checkStructDomsAt_CheckM (CL_fueledOps mode FF) env off fvs doms j
Proof
  rpt gen_tac >> Induct_on `j` >>
  simp [CL_checkStructDomsAt_FueledM_def, CL_checkStructDomsAt_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def,
        bridge_if_apply, CL_unwrapOr_atF, CL_fueledOpsM_isDefEq_atF]
QED

(* Lean: ConLeche.checkStructProjTable_datF  Verify_BridgeDecl.lean:114 *)
Theorem CL_checkStructProjTable_datF:
  !(t:CL_ProjTable) (env:CL_Env) (FF:num).
    CL_checkStructProjTable_FueledM t env FF = CL_checkStructProjTable_CheckM t env
Proof
  simp [CL_checkStructProjTable_FueledM_def, CL_checkStructProjTable_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        bridge_if_apply]
QED

(* Lean: ConLeche.fueledOpsM_whnf_atF  Verify_BridgeDecl.lean:121 *)
Theorem CL_fueledOpsM_whnf_atF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (FF:num).
    (CL_fueledOpsM mode).whnf env d a FF = (CL_fueledOps mode FF).whnf env d a
Proof
  simp [CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.whnfTelescope_datF  Verify_BridgeDecl.lean:124 *)
Theorem CL_whnfTelescope_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (i:num) (n:num) (e:CL_Expr).
    CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e FF =
      CL_whnfTelescope_CheckM (CL_fueledOps mode FF) env i n e
Proof
  rpt gen_tac >> qid_spec_tac `e` >> qid_spec_tac `i` >> Induct_on `n` >>
  rpt gen_tac >>
  simp [CL_whnfTelescope_FueledM_def, CL_whnfTelescope_CheckM_def,
        CL_FueledM_bind_def, CL_fueledOpsM_whnf_atF] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> qx_gen_tac `w` >>
  Cases_on `w` >>
  simp [CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> qx_gen_tac `r` >> Cases_on `r` >> simp []
QED

(* Lean: ConLeche.checkSumTele_datF  Verify_BridgeDecl.lean:146 *)
Theorem CL_checkSumTele_datF:
  !(n:num) (cvTa0:CL_ConstantVal) (FF:num).
    CL_checkSumTele_FueledM n cvTa0 FF = CL_checkSumTele_CheckM n cvTa0
Proof
  rpt gen_tac >> Cases_on `CL_Expr_stripPis n cvTa0.type` >>
  simp [CL_checkSumTele_FueledM_def, CL_checkSumTele_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def] >>
  PairCases_on `x` >> Cases_on `x1` >>
  simp [CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

Theorem bridge_lift_atF:
  CL_liftFueled_FueledM what oo FF = CL_liftFueled_CheckM what oo
Proof
  Cases_on `oo` >>
  simp [CL_liftFueled_FueledM_def, CL_liftFueled_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.checkStructFieldSortsI_datF  Verify_BridgeDecl.lean:154 *)
Theorem CL_checkStructFieldSortsI_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (isProp:bool) (large:bool) (s:CL_Level) (nP:num) (fvs:CL_Expr list) (idxArgs:CL_Expr list) (FF:num) (j:num).
    CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env isProp large s nP fvs idxArgs j FF =
      CL_checkStructFieldSortsI_CheckM (CL_fueledOps mode FF) env isProp large s nP fvs idxArgs j
Proof
  rpt gen_tac >> qid_spec_tac `large` >> qid_spec_tac `isProp` >> Induct_on `j` >>
  simp [CL_checkStructFieldSortsI_FueledM_def, CL_checkStructFieldSortsI_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def,
        bridge_if_apply, CL_unwrapOr_atF, CL_fueledOpsM_inferType_atF,
        CL_fueledOpsM_ensureSort_atF, bridge_lift_atF]
QED

(* Lean: ConLeche.reducedFormer_datF  Verify_BridgeDecl.lean:177 *)
Theorem CL_reducedFormer_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (n:num) (FF:num).
    CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n FF =
      CL_reducedFormer_CheckM (CL_fueledOps mode FF) env cv n
Proof
  rpt gen_tac >>
  simp [CL_reducedFormer_FueledM_def, CL_reducedFormer_CheckM_def,
        CL_whnfTelescope_datF, CL_FueledM_bind_def, CL_FueledM_pure_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> qx_gen_tac `r` >> Cases_on `r` >> simp []
QED

(* Lean: ConLeche.familyTelescope_datF  Verify_BridgeDecl.lean:184 *)
Theorem CL_familyTelescope_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (FF:num).
    CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps FF =
      CL_familyTelescope_CheckM (CL_fueledOps mode FF) env cv caps
Proof
  simp [CL_familyTelescope_FueledM_def, CL_familyTelescope_CheckM_def,
        CL_reducedFormer_datF, CL_FueledM_bind_def, CL_FueledM_pure_def,
        bridge_if_apply]
QED
