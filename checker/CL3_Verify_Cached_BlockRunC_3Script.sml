Theory CL3_Verify_Cached_BlockRunC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CL_Kernel_ExprOps_1 CLT_Verify_Shift CL3_Verify_Cached_BridgeCS3_1
  CL3_Verify_Cached_BridgeCS3_2 CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.openers_drop_fvarTypeD_WScoped  Verify_Cached_BlockRunC.lean:178 *)
Theorem CL_Cached_openers_drop_fvarTypeD_WScoped:
  !(n:num) (k:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e 0 = SOME (fvs, body) ==>
    CL_Expr_WScoped 0 e ==>
    (!(i:num) (x:CL_Expr). oEL i (DROP k fvs) = SOME x ==> CL_Expr_WScoped (k + i) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x))
Proof
  rw [oEL_DROP] >>
  qspecl_then [`n`, `0`, `e`, `fvs`, `body`] mp_tac
    CL_Cached_openers_fvarTypeD_WScoped >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`k + i`, `x`] mp_tac) >> simp []
QED
