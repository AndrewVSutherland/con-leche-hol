Theory CL3_Verify_Rules_RedBridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Rules_Rel CLT_Kernel_Env CL_Kernel_Name_1 CL3_Verify_Rules_Defs_1 CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reduceNat_bridge_succ[local]:
  CL_Rules_WhnfBridge mu eager env fuel /\
  CL_reduceNatFueled mu eager env fuel d
    (CL_Expr_app (CL_Expr_const c []) a) = CL_Except_ok (SOME e2) ==>
  CL_Rules_Red env d (CL_Expr_app (CL_Expr_const c []) a) e2
Proof
  simp [CL_Rules_WhnfBridge_def, CL_reduceNatFueled_def,
        CL_reduceNat_CheckM_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (Q.X_CHOOSE_THEN ‘wa’ strip_assume_tac)) >>
  Cases_on ‘CL_rawNatLitQ wa’ >> gvs [] >>
  irule CL_Rules_Red_natSucc >> simp [] >> qexists_tac ‘wa’ >>
  metis_tac []
QED

Theorem reduceNat_bridge_bin[local]:
  CL_Rules_WhnfBridge mu eager env fuel /\
  CL_reduceNatFueled mu eager env fuel d
    (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) = CL_Except_ok (SOME e2) ==>
  CL_Rules_Red env d (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) e2
Proof
  simp [CL_Rules_WhnfBridge_def, CL_reduceNatFueled_def,
        CL_reduceNat_CheckM_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (Q.X_CHOOSE_THEN ‘wa’ strip_assume_tac)) >>
  pop_assum mp_tac >>
  Cases_on ‘CL_rawNatLitQ wa’ >> simp [CL_Except_bind_ok] >>
  disch_then (Q.X_CHOOSE_THEN ‘wb’ strip_assume_tac) >>
  ‘MEM c CL_Rules_natBinOpNames’ by
    (simp [CL_Rules_natBinOpNames_def, CL_natDivModNames_def] >>
     qpat_x_assum ‘c = CL_natAddName \/ _’ mp_tac >> metis_tac []) >>
  qpat_x_assum ‘c = CL_natAddName \/ _’ kall_tac >>
  Cases_on ‘CL_rawNatLitQ wb’ >> gvs [] >>
  metis_tac [CL_Rules_Red_natOp]
QED

(* Lean: ConLeche.Rules.reduceNat_bridge  Verify_Rules_RedBridge.lean:31 *)
Theorem CL_Rules_reduceNat_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    (!(d:num) (e:CL_Expr) (e2:CL_Expr).
       CL_reduceNatFueled mu eager env fuel d e = CL_Except_ok (SOME e2) ==> CL_Rules_Red env d e e2)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘e’ >>
  TRY (simp [CL_reduceNatFueled_def, CL_reduceNat_CheckM_def] >> NO_TAC) >>
  rename1 ‘CL_Expr_app f a’ >> Cases_on ‘f’ >>
  TRY (simp [CL_reduceNatFueled_def, CL_reduceNat_CheckM_def] >> NO_TAC)
  >- (rename1 ‘CL_Expr_const c us’ >> Cases_on ‘us’ >>
      TRY (simp [CL_reduceNatFueled_def, CL_reduceNat_CheckM_def] >> NO_TAC) >>
      metis_tac [reduceNat_bridge_succ]) >>
  rename1 ‘CL_Expr_app (CL_Expr_app f a1) a’ >> Cases_on ‘f’ >>
  TRY (simp [CL_reduceNatFueled_def, CL_reduceNat_CheckM_def] >> NO_TAC) >>
  rename1 ‘CL_Expr_const c us’ >> Cases_on ‘us’ >>
  TRY (simp [CL_reduceNatFueled_def, CL_reduceNat_CheckM_def] >> NO_TAC) >>
  metis_tac [reduceNat_bridge_bin]
QED
