Theory CL3_PinGen_Certs_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_PinGen_Certs_1 CL3_PinGen_Certs_2 CL3_PinGen_Certs_3 CL3_PinGen_Certs_4 CL3_PinGen_Certs_5
  CL3_PinGen_Certs_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pin_lor_zero_right:
  !n. CL_Nat_lor n 0 = n
Proof
  gen_tac >> Cases_on `n = 0` >>
  simp [CL_Nat_lor_def, Once CL_Nat_bitwise_def]
QED

(* Lean: ConLeche.PinGen.lorRecCert  PinGen_Certs.lean:445 *)
Theorem CL_PinGen_lorRecCert:
  !(x:num) (y:num). SUC 0 <= x ==> CL_Nat_lor x y = SUC (SUC 0) * (CL_Nat_lor (x DIV SUC (SUC 0)) (y DIV SUC (SUC 0))) + (((x MOD SUC (SUC 0)) + (y MOD SUC (SUC 0))) - (x MOD SUC (SUC 0)) * (y MOD SUC (SUC 0)))
Proof
  rpt strip_tac >>
  `SUC (SUC 0) = 2` by decide_tac >> pop_assum SUBST1_TAC >>
  `x <> 0` by decide_tac >>
  Cases_on `y = 0`
  >- (simp [pin_lor_zero_right] >>
      mp_tac (Q.SPEC `x` (MP (Q.SPEC `2` DIVISION) (DECIDE ``0 < 2``))) >>
      simp [MULT_COMM]) >>
  simp [CL_Nat_lor_def] >>
  CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [CL_Nat_bitwise_def])) >>
  Cases_on `EVEN x` >> Cases_on `EVEN y` >>
  ONCE_REWRITE_TAC [TIMES2] >> simp [MOD_2]
QED
