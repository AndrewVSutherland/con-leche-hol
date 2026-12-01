Theory CL3_Verify_Cached_OpsC_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.wscopedB_of_fvarsBelow_zero  Verify_Cached_OpsC.lean:973 *)
Theorem CL_Expr_wscopedB_of_fvarsBelow_zero:
  !(e:CL_Expr). CL_Expr_fvarsBelow 0 e ==> (!(d:num). CL_Expr_wscopedB d e)
Proof
  Induct_on `e` >> simp [CL_Expr_fvarsBelow_def, CL_Expr_wscopedB_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.wscopedBP_cut_spec  Verify_Cached_OpsC.lean:982 *)
Theorem CL_Expr_wscopedBP_cut_spec:
  !(e:CL_Expr) (d:num). CL_Expr_fvarB e = 0 ==> (T <=> CL_Expr_wscopedB d e)
Proof
  rw [] >> irule CL_Expr_wscopedB_of_fvarsBelow_zero >>
  irule CL_Expr_fvarB_le >> simp []
QED

(* Lean: ConLeche.Expr.wscopedBP_spec  Verify_Cached_OpsC.lean:988 *)
Theorem CL_Expr_wscopedBP_spec:
  !(e:CL_Expr) (d:num). CL_Expr_wscopedBP e d <=> CL_Expr_wscopedB d e
Proof
  Induct_on `e` >> ONCE_REWRITE_TAC [CL_Expr_wscopedBP_def] >>
  rpt gen_tac >> COND_CASES_TAC >> simp [] >>
  TRY (irule (SIMP_RULE bool_ss [] CL_Expr_wscopedBP_cut_spec) >>
       first_assum ACCEPT_TAC) >>
  fs [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedBC_spec  Verify_Cached_OpsC.lean:1038 *)
Theorem CL_Expr_wscopedBC_spec:
  !(d:num) (e:CL_Expr). CL_Expr_wscopedBC d e <=> CL_Expr_wscopedB d e
Proof
  rpt gen_tac >> Cases_on `CL_Expr_fvarB e = 0` >>
  simp [CL_Expr_wscopedBC_def, CL_Expr_wscopedBP_spec] >>
  metis_tac [CL_Expr_wscopedBP_cut_spec]
QED
