Theory CL3_PinGen_Certs_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_PinGen_Certs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.bleOneFalse  PinGen_Certs.lean:256 *)
Theorem CL_PinGen_bleOneFalse:
  !(x:num). ~(SUC 0 <= x) ==> x = 0
Proof
  Cases_on ‘x’ >> simp []
QED

(* Lean: ConLeche.PinGen.bleOneTrue  PinGen_Certs.lean:262 *)
Theorem CL_PinGen_bleOneTrue:
  !(x:num). SUC 0 <= x ==> x <> 0
Proof
  rpt strip_tac >> fs []
QED
