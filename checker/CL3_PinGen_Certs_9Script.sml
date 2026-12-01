Theory CL3_PinGen_Certs_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_PinGen_Certs_1 CL3_PinGen_Certs_2 CL3_PinGen_Certs_3 CL3_PinGen_Certs_4 CL3_PinGen_Certs_5
  CL3_PinGen_Certs_6 CL3_PinGen_Certs_7 CL3_PinGen_Certs_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.xorRecCert  PinGen_Certs.lean:488 *)
Theorem CL_PinGen_xorRecCert:
  !(x:num) (y:num). SUC 0 <= x ==> CL_Nat_xor x y = SUC (SUC 0) * (CL_Nat_xor (x DIV SUC (SUC 0)) (y DIV SUC (SUC 0))) + (((x MOD SUC (SUC 0)) + (y MOD SUC (SUC 0))) MOD SUC (SUC 0))
Proof
  PURE_REWRITE_TAC [GSYM ONE, GSYM TWO, CL_Nat_xor_def] >>
  rpt strip_tac >>
  `!n. CL_Nat_bitwise (\a b. a <> b) n 0 = n` by
    simp [Once CL_Nat_bitwise_def] >>
  Cases_on `y = 0`
  >- (simp [ZERO_DIV, ZERO_MOD, MOD_MOD] >>
      ONCE_REWRITE_TAC [MULT_COMM] >>
      metis_tac [DIVISION, DECIDE ``0 < 2``]) >>
  `x <> 0` by decide_tac >>
  `!n. n MOD 2 = 0 \/ n MOD 2 = 1` by
    (gen_tac >> `n MOD 2 < 2` by simp [MOD_LESS] >> decide_tac) >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Nat_bitwise_def])) >>
  qpat_x_assum `!n. n MOD 2 = 0 \/ n MOD 2 = 1`
    (fn th => qspec_then `x` strip_assume_tac th >>
              qspec_then `y` strip_assume_tac th) >>
  asm_rewrite_tac [LET_THM] >> simp [] >> decide_tac
QED
