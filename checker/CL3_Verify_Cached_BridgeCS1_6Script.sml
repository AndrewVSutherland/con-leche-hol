Theory CL3_Verify_Cached_BridgeCS1_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_NatOpPinSet CLT3_Kernel_Checker CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Level CL3_Kernel_Checker_1 CL3_Verify_Cached_BridgeCS1_1
  CL3_Verify_Cached_BridgeCS1_2 CL3_Verify_Cached_BridgeCS1_3 CL3_Verify_Cached_BridgeCS1_4
  CL3_Verify_Cached_BridgeCS1_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.divModDeclPin_hasFvar  Verify_Cached_BridgeCS1.lean:151 *)
Theorem CL_Cached_divModDeclPin_hasFvar:
  !(ps:CL_NatOpPinSet) (env:CL_Env) (c:CL_Name) (value':CL_Expr).
    CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' ==>
    ~CL_Expr_hasFvar (CL_divModDeclPin ps c)
Proof
  rw [CL_divModPinGuard_def]
QED

(* Lean: ConLeche.Cached.divModTypePins_hasFvar  Verify_Cached_BridgeCS1.lean:158 *)
Theorem CL_Cached_divModTypePins_hasFvar:
  !(ps:CL_NatOpPinSet) (env:CL_Env) (c:CL_Name) (value':CL_Expr).
    CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' ==>
    (!(p:CL_Name # CL_Expr).
       MEM p (CL_divModTypePins ps c) ==>
       ~CL_Expr_hasFvar (CL_typePinStored env (FST p)) /\ ~CL_Expr_hasFvar (SND p))
Proof
  rw [CL_divModPinGuard_def, EVERY_MEM] >>
  first_x_assum (qspec_then `p` mp_tac) >> simp []
QED
