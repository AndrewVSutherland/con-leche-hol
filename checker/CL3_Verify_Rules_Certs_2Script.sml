Theory CL3_Verify_Rules_Certs_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Rules_Rel CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT_Kernel_Level CL3_Kernel_TypeChecker_1 CL3_Verify_Rules_Defs_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Rules_Derived_1 CL3_Rules_Derived_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Rules_Certs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem cert_bind_true[local]:
  CL_Except_bind x (\r. if r then CL_Except_ok T else y) = CL_Except_ok T <=>
  x = CL_Except_ok T \/ (x = CL_Except_ok F /\ y = CL_Except_ok T)
Proof
  Cases_on `x` >> simp [CL_Except_bind_simps] >>
  rename1 `if (r:bool) then _ else _` >> Cases_on `r` >> simp []
QED

(* Lean: ConLeche.Rules.stuckIrrel_bridge  Verify_Rules_Certs.lean:229 *)
Theorem CL_Rules_stuckIrrel_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_stuckIrrelFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >>
  fs [CL_stuckIrrelFueled_def, CL_stuckIrrel_CheckM_def,
      GSYM CL_structEtaCertFueled_def, GSYM CL_structUnitCertFueled_def,
      GSYM CL_proofIrrelFueled_def, cert_bind_true] >>
  metis_tac [CL_Rules_structEtaCert_bridge, CL_Rules_DefEq_structEtaR,
             CL_Rules_structUnitCert_bridge, CL_Rules_proofIrrel_bridge]
QED

(* Lean: ConLeche.Rules.defeqSpine_bridge  Verify_Rules_Certs.lean:266 *)
Theorem CL_Rules_defeqSpine_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_defeqSpineFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >>
  drule CL_defeqSpine_inv >> strip_tac >>
  `CL_Rules_DefEqList env d (REVERSE (CL_Expr_getAppArgs a))
     (REVERSE (CL_Expr_getAppArgs b))` by metis_tac [CL_Rules_defEqList_bridge] >>
  drule_then assume_tac CL_Rules_DefEqList_reverse >>
  fs [REVERSE_REVERSE] >>
  metis_tac [CL_Rules_DefEq_constSpine]
QED
