Theory CL3_Verify_Cached_BridgeCS1_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Env CLT3_Kernel_Checker
  CLT3_Kernel_CoreDefs CLT_Kernel_Level CLT_Verify_Shift CL3_Verify_BridgeWfImp_1 CL3_Kernel_Checker_1
  CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2 CL3_Verify_Cached_BridgeCS1_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.divModCertApplied_wscoped  Verify_Cached_BridgeCS1.lean:94 *)
Theorem CL_Cached_divModCertApplied_wscoped:
  !(env:CL_Env) (c:CL_Name) (annVal:CL_Expr).
    ~CL_Expr_hasFvar annVal ==>
    (!(hyps:CL_Expr list) (eqE:CL_Expr) (proof:CL_Expr).
       (!(hyp:CL_Expr). MEM hyp hyps ==> CL_Expr_wscopedB 2 hyp) ==>
       CL_divModCertGuard env c annVal hyps eqE proof ==>
       CL_Expr_WScoped 4
         (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
            (MAP (CL_Expr_substConst0 c annVal) hyps)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_divModCertGuard_def] >> rpt strip_tac >>
  irule CL_Expr_WScoped_of_wscopedB >>
  irule CL_divModCertApplied_wscopedB >>
  simp [MEM_MAP] >> metis_tac [CL_wscopedB_substConst0]
QED
