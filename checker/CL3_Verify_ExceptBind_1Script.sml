Theory CL3_Verify_ExceptBind_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.exceptBind_ok  Verify_ExceptBind.lean:13 *)
Theorem CL_exceptBind_ok:
  !(x:('eps, 'alpha) CL_Except) (f:'alpha -> ('eps, 'beta) CL_Except) (b:'beta).
    CL_Except_bind x f = CL_Except_ok b ==> (?(a:'alpha). x = CL_Except_ok a /\ f a = CL_Except_ok b)
Proof
  simp [CL_Except_bind_ok]
QED
