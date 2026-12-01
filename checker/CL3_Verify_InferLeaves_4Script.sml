Theory CL3_Verify_InferLeaves_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_EnvWF
  CL3_Kernel_TypeChecker_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnf_fvarLeaves  Verify_InferLeaves.lean:641 *)
Theorem CL_whnf_fvarLeaves:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr).
       CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  qpat_x_assum `CL_EnvWF env` (fn h =>
    ACCEPT_TAC (CONJUNCT2 (Q.SPEC `fuel`
      (MP (Q.SPECL [`mode`, `eager`, `env`] CL_whnfPres_fvarLeaves) h))))
QED

(* Lean: ConLeche.whnf_looseBVars  Verify_InferLeaves.lean:648 *)
Theorem CL_whnf_looseBVars:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr).
       CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
       CL_Expr_looseBVarsBounded 0 e ==>
       CL_Expr_looseBVarsBounded 0 e')
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  qpat_x_assum `CL_EnvWF env` (fn h =>
    ACCEPT_TAC (CONJUNCT2 (Q.SPEC `fuel`
      (MP (Q.SPECL [`mode`, `eager`, `env`] CL_whnfPres_looseBVars) h))))
QED
