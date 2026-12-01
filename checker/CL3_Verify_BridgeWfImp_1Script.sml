Theory CL3_Verify_BridgeWfImp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT3_Kernel_Checker CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env
  CLT3_Kernel_Env CLT_Kernel_Level CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.wscopedB_of_not_hasFvar  Verify_BridgeWfImp.lean:41 *)
Theorem CL_wscopedB_of_not_hasFvar:
  !(e:CL_Expr). ~CL_Expr_hasFvar e ==> (!(d:num). CL_Expr_wscopedB d e)
Proof
  Induct >> simp [CL_Expr_hasFvar_def, CL_Expr_wscopedB_def] >> metis_tac []
QED

(* Lean: ConLeche.natOpEquations_wscopedB  Verify_BridgeWfImp.lean:49 *)
Theorem CL_natOpEquations_wscopedB:
  !(c:CL_Name).
    MEM c CL_natOpNames ==>
    (!(eq:CL_Expr # CL_Expr).
       MEM eq (CL_natOpEquations 0 c) ==> CL_Expr_wscopedB 2 (FST eq) /\ CL_Expr_wscopedB 2 (SND eq))
Proof
  rpt gen_tac >> strip_tac >> simp [CL_natOpEquations_def] >>
  rpt COND_CASES_TAC >> simp [MEM, CL_Expr_wscopedB_def] >>
  rpt strip_tac >> gvs [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.wscopedB_substConst0  Verify_BridgeWfImp.lean:66 *)
Theorem CL_wscopedB_substConst0:
  !(n:CL_Name) (r:CL_Expr).
    ~CL_Expr_hasFvar r ==>
    (!(e:CL_Expr) (d:num). CL_Expr_wscopedB d e ==> CL_Expr_wscopedB d (CL_Expr_substConst0 n r e))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_substConst0_def, CL_Expr_wscopedB_def, COND_RAND] >>
  metis_tac [CL_wscopedB_of_not_hasFvar]
QED

(* Lean: ConLeche.divModCertStmts_wscopedB  Verify_BridgeWfImp.lean:85 *)
Theorem CL_divModCertStmts_wscopedB:
  !(c:CL_Name).
    MEM c CL_natDivModNames ==>
    (!(st:CL_Expr list # CL_Expr).
       MEM st (CL_divModCertStmts c) ==>
       (!(hyp:CL_Expr). MEM hyp (FST st) ==> CL_Expr_wscopedB 2 hyp) /\ CL_Expr_wscopedB 4 (SND st))
Proof
  rpt gen_tac >> strip_tac >> simp [CL_divModCertStmts_def] >>
  rpt COND_CASES_TAC >> simp [MEM, CL_Expr_wscopedB_def] >>
  rpt strip_tac >> gvs [CL_Expr_wscopedB_def]
QED

Theorem bridge_wscopedB_mono[local]:
  !e d d'. d <= d' ==> CL_Expr_wscopedB d e ==> CL_Expr_wscopedB d' e
Proof
  Induct >> simp [CL_Expr_wscopedB_def] >> metis_tac [LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.divModCertApplied_wscopedB  Verify_BridgeWfImp.lean:95 *)
Theorem CL_divModCertApplied_wscopedB:
  !(proofS:CL_Expr) (hyps:CL_Expr list).
    ~CL_Expr_hasFvar proofS ==>
    (!(hyp:CL_Expr). MEM hyp hyps ==> CL_Expr_wscopedB 2 hyp) ==>
    CL_Expr_wscopedB 4 (CL_divModCertApplied proofS hyps)
Proof
  rpt strip_tac >>
  `CL_Expr_wscopedB 4 proofS` by metis_tac [CL_wscopedB_of_not_hasFvar] >>
  simp [CL_divModCertApplied_def] >>
  rpt (CASE_TAC >> gvs [CL_Expr_wscopedB_def]) >>
  metis_tac [bridge_wscopedB_mono, DECIDE ``2 <= (3:num)``]
QED

(* Lean: ConLeche.checkConstantVal_typeWF  Verify_BridgeWfImp.lean:123 *)
Theorem CL_checkConstantVal_typeWF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv F F F = CL_Except_ok () ==>
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    CL_Expr_looseBVarsBounded 0 cv.type
Proof
  rpt gen_tac >> simp [CL_checkConstantVal_CheckM_def, CL_Except_bind_simps] >>
  rpt COND_CASES_TAC >> simp []
QED
