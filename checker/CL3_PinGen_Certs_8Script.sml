Theory CL3_PinGen_Certs_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_PinGen_Certs_2 CL3_PinGen_Certs_4 CL3_PinGen_Certs_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.lorBaseCert  PinGen_Certs.lean:478 *)
Theorem CL_PinGen_lorBaseCert:
  !(x:num) (y:num). ~(SUC 0 <= x) ==> CL_Nat_lor x y = y
Proof
  Cases_on `x` >> simp [CL_Nat_lor_def, Once CL_Nat_bitwise_def]
QED
