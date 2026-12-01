Theory CL3_PinGen_Certs_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_PinGen_Certs_1 CL3_PinGen_Certs_2 CL3_PinGen_Certs_3 CL3_PinGen_Certs_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.landRecCert  PinGen_Certs.lean:406 *)
Theorem CL_PinGen_landRecCert:
  !(x:num) (y:num). SUC 0 <= x ==> CL_Nat_land x y = SUC (SUC 0) * (CL_Nat_land (x DIV SUC (SUC 0)) (y DIV SUC (SUC 0))) + (x MOD SUC (SUC 0)) * (y MOD SUC (SUC 0))
Proof
  rpt strip_tac >>
  `x <> 0` by decide_tac >>
  `SUC (SUC 0) = 2` by decide_tac >>
  simp [CL_Nat_land_def] >>
  Cases_on `y = 0` >-
    (`!n. CL_Nat_bitwise (\a b. a /\ b) n 0 = 0` by
       (gen_tac >> CONV_TAC (LAND_CONV (REWR_CONV CL_Nat_bitwise_def)) >>
        Cases_on `n = 0` >> simp []) >>
     fs []) >>
  CONV_TAC (LAND_CONV (REWR_CONV CL_Nat_bitwise_def)) >>
  ONCE_REWRITE_TAC [TIMES2] >> fs [] >>
  simp [MOD_2] >> Cases_on `EVEN x` >> Cases_on `EVEN y` >> simp []
QED
