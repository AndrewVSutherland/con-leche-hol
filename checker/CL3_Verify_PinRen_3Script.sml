Theory CL3_Verify_PinRen_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Denote_Pinned
  CLT_Verify_EnvPreds CLT_Verify_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natSuccOk_len  Verify_PinRen.lean:455 *)
Theorem CL_Verify_natSuccOk_len:
  !(oo:CL_ConstantInfo option).
    CL_natSuccOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 0)
Proof
  Cases_on `oo` >> simp [CL_natSuccOk_def] >>
  Cases_on `x` >> simp [CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def, NULL_EQ]
QED
(* Lean: ConLeche.Verify.stringOfListTyOk_len  Verify_PinRen.lean:462 *)
Theorem CL_Verify_stringOfListTyOk_len:
  !(oo:CL_ConstantInfo option).
    CL_stringOfListTyOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 0)
Proof
  Cases_on `oo` >> simp [CL_stringOfListTyOk_def, NULL_EQ]
QED
(* Lean: ConLeche.Verify.charTyOk_len  Verify_PinRen.lean:469 *)
Theorem CL_Verify_charTyOk_len:
  !(oo:CL_ConstantInfo option).
    CL_charTyOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 0)
Proof
  Cases_on `oo` >> simp [CL_charTyOk_def, NULL_EQ]
QED
(* Lean: ConLeche.Verify.charOfNatTyOk_len  Verify_PinRen.lean:476 *)
Theorem CL_Verify_charOfNatTyOk_len:
  !(oo:CL_ConstantInfo option).
    CL_charOfNatTyOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 0)
Proof
  Cases_on `oo` >> simp [CL_charOfNatTyOk_def, NULL_EQ]
QED
(* Lean: ConLeche.Verify.listNilTyOk_len  Verify_PinRen.lean:483 *)
Theorem CL_Verify_listNilTyOk_len:
  !(oo:CL_ConstantInfo option).
    CL_listNilTyOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 1)
Proof
  Cases_on `oo` >> simp [CL_listNilTyOk_def] >>
  Cases_on `(CL_ConstantInfo_toConstantVal x).levelParams` >> simp [] >>
  Cases_on `t` >> simp []
QED
(* Lean: ConLeche.Verify.listConsTyOk_len  Verify_PinRen.lean:495 *)
Theorem CL_Verify_listConsTyOk_len:
  !(oo:CL_ConstantInfo option).
    CL_listConsTyOk oo ==>
    (?(c:CL_ConstantInfo). oo = SOME c /\ LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 1)
Proof
  Cases_on `oo` >> simp [CL_listConsTyOk_def] >>
  Cases_on `(CL_ConstantInfo_toConstantVal x).levelParams` >> simp [] >>
  Cases_on `t` >> simp []
QED
