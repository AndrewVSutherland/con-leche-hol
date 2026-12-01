Theory CL3_Verify_Deep_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_ExprOps
  CLT_Verify_EnvWF CL3_Kernel_TypeChecker_1 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3
  CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9
  CL3_Verify_Deep_10 CL3_Verify_Deep_11 CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14
  CL3_Verify_Deep_15 CL3_Verify_Deep_16 CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnf_depth_inv  Verify_Deep.lean:3113 *)
Theorem CL_whnf_depth_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num) (e:CL_Expr).
       CL_Expr_wscopedB d1 e ==>
       CL_Expr_wscopedB d2 e ==>
       CL_whnf mode eager env fuel d1 e = CL_whnf mode eager env fuel d2 e)
Proof
  rpt strip_tac >>
  metis_tac [LESS_EQ_CASES, CL_Expr_WScoped_of_wscopedB, CL_whnf_depth_le]
QED

(* Lean: ConLeche.inferTypeCore_depth_inv  Verify_Deep.lean:3122 *)
Theorem CL_inferTypeCore_depth_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num) (e:CL_Expr).
       CL_Expr_wscopedB d1 e ==>
       CL_Expr_wscopedB d2 e ==>
       CL_inferTypeCore mode eager env fuel d1 e = CL_inferTypeCore mode eager env fuel d2 e)
Proof
  rpt strip_tac >>
  metis_tac [LESS_EQ_CASES, CL_Expr_WScoped_of_wscopedB, CL_inferTypeCore_depth_le]
QED

(* Lean: ConLeche.inferTypeIO_depth_inv  Verify_Deep.lean:3132 *)
Theorem CL_inferTypeIO_depth_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num) (e:CL_Expr).
       CL_Expr_wscopedB d1 e ==>
       CL_Expr_wscopedB d2 e ==>
       CL_inferTypeIO mode eager env fuel d1 e = CL_inferTypeIO mode eager env fuel d2 e)
Proof
  rpt strip_tac >>
  metis_tac [LESS_EQ_CASES, CL_Expr_WScoped_of_wscopedB, CL_inferTypeIO_depth_le]
QED

(* Lean: ConLeche.isDefEqCore_depth_inv  Verify_Deep.lean:3142 *)
Theorem CL_isDefEqCore_depth_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d1:num) (d2:num) (a:CL_Expr) (b:CL_Expr).
       CL_Expr_wscopedB d1 a ==>
       CL_Expr_wscopedB d1 b ==>
       CL_Expr_wscopedB d2 a ==>
       CL_Expr_wscopedB d2 b ==>
       CL_isDefEqCore mode eager env fuel d1 a b = CL_isDefEqCore mode eager env fuel d2 a b)
Proof
  rpt strip_tac >>
  metis_tac [LESS_EQ_CASES, CL_Expr_WScoped_of_wscopedB, CL_isDefEqCore_depth_le]
QED
