Theory CL3_Verify_Cached_DiscC1_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT3_Cached_StateC CLT_Kernel_CoreDefs
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.reduceNat_nested  Verify_Cached_DiscC1.lean:374 *)
Theorem CL_Cached_reduceNat_nested_CheckM:
  !(r:CL_CoreFns_CheckM) (env:CL_Env) (d:num) (e:CL_Expr).
    CL_reduceNat_CheckM r env d e =
      (case e of
         CL_Expr_app f1 b =>
             (case f1 of
                CL_Expr_const c us =>
                    (case us of
                       [] => CL_reduceNat_CheckM r env d (CL_Expr_app (CL_Expr_const c []) b)
                     | _ :: _ => CL_Except_ok NONE)
              | CL_Expr_app f2 a =>
                    (case f2 of
                       CL_Expr_const c us =>
                           (case us of
                              [] =>
                                  CL_reduceNat_CheckM r env d
                                    (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b)
                            | _ :: _ => CL_Except_ok NONE)
                     | _ => CL_Except_ok NONE)
              | _ => CL_Except_ok NONE)
       | _ => CL_Except_ok NONE)
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_reduceNat_CheckM_def] >>
  rename1 `CL_reduceNat_CheckM r env d (CL_Expr_app f1 b)` >>
  Cases_on `f1` >> simp [CL_reduceNat_CheckM_def] >>
  TRY (rename1 `CL_reduceNat_CheckM r env d (CL_Expr_app (CL_Expr_app f2 a) b)` >>
       Cases_on `f2` >> simp [CL_reduceNat_CheckM_def]) >>
  rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_CheckM_def]
QED

(* Lean: ConLeche.Cached.nameIsC_eq  Verify_Cached_DiscC1.lean:414 *)
Theorem CL_Cached_nameIsC_eq:
  !(c:CL_Name) (n:CL_Name). CL_Cached_nameIsC c n <=> c = n
Proof
  simp [CL_Cached_nameIsC_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.NatBinOp.ofName?_eq  Verify_Cached_DiscC1.lean:420 *)
Theorem CL_Cached_NatBinOp_ofNameQ_eq:
  !(c:CL_Name).
    CL_Cached_NatBinOp_ofNameQ c =
      (if c = CL_natAddName then
         SOME CL_Cached_NatBinOp_add
       else if c = CL_natSubName then
         SOME CL_Cached_NatBinOp_sub
       else if c = CL_natMulName then
         SOME CL_Cached_NatBinOp_mul
       else if c = CL_natPowName then
         SOME CL_Cached_NatBinOp_pow
       else if c = CL_natBeqName then
         SOME CL_Cached_NatBinOp_beq
       else if c = CL_natBleName then
         SOME CL_Cached_NatBinOp_ble
       else if c = CL_natDivName then
         SOME CL_Cached_NatBinOp_div
       else if c = CL_natModName then
         SOME CL_Cached_NatBinOp_mod
       else if c = CL_natGcdName then
         SOME CL_Cached_NatBinOp_gcd
       else if c = CL_natLandName then
         SOME CL_Cached_NatBinOp_land
       else if c = CL_natLorName then
         SOME CL_Cached_NatBinOp_lor
       else if c = CL_natXorName then
         SOME CL_Cached_NatBinOp_xor
       else if c = CL_natShiftLeftName then
         SOME CL_Cached_NatBinOp_shiftLeft
       else if c = CL_natShiftRightName then
         SOME CL_Cached_NatBinOp_shiftRight
       else
         NONE)
Proof
  simp [CL_Cached_NatBinOp_ofNameQ_def, CL_Cached_nameIsC_eq]
QED

Theorem natDispatch_str_inj[local]:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  `!c. CL_Char_toNat (CL_Char_ofNat (ORD c)) = ORD c` by
    (gen_tac >>
     `ORD c < 55296` by (mp_tac (Q.SPEC `c` ORD_BOUND) >> decide_tac) >>
     simp [CL_Char_ofNat_def] >>
     irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []) >>
  rpt gen_tac >> eq_tac >> simp [] >> disch_then
    (mp_tac o AP_TERM ``MAP (CHR o CL_Char_toNat)``) >>
  simp [CL_Str_def, MAP_MAP_o, o_DEF]
QED

(* Lean: ConLeche.Cached.NatBinOp.ofName?_some  Verify_Cached_DiscC1.lean:432 *)
Theorem CL_Cached_NatBinOp_ofNameQ_some:
  !(c:CL_Name) (opp:CL_Cached_NatBinOp).
    CL_Cached_NatBinOp_ofNameQ c = SOME opp ==>
    (c = CL_natAddName \/
     c = CL_natSubName \/
     c = CL_natMulName \/
     c = CL_natPowName \/
     c = CL_natBeqName \/
     c = CL_natBleName \/
     c = CL_natDivName \/
     c = CL_natModName \/
     c = CL_natGcdName \/
     c = CL_natLandName \/
     c = CL_natLorName \/
     c = CL_natXorName \/
     c = CL_natShiftLeftName \/
     c = CL_natShiftRightName) /\
    (!(a:num) (b:num). CL_natOpResult c a b = SOME (CL_Cached_NatBinOp_result opp a b))
Proof
  rpt gen_tac >> simp [CL_Cached_NatBinOp_ofNameQ_eq] >>
  rpt (IF_CASES_TAC >> simp []) >>
  gvs [CL_natOpResult_def, CL_Cached_NatBinOp_result_def, natDispatch_str_inj,
      CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
      CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
      CL_natBleName_def, CL_natDivName_def, CL_natModName_def,
      CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
      CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def]
QED

(* Lean: ConLeche.Cached.NatBinOp.ofName?_none  Verify_Cached_DiscC1.lean:485 *)
Theorem CL_Cached_NatBinOp_ofNameQ_none:
  !(c:CL_Name).
    CL_Cached_NatBinOp_ofNameQ c = NONE ==>
    ~(c = CL_natAddName \/
      c = CL_natSubName \/
      c = CL_natMulName \/
      c = CL_natPowName \/
      c = CL_natBeqName \/
      c = CL_natBleName \/
      c = CL_natDivName \/
      c = CL_natModName \/
      c = CL_natGcdName \/
      c = CL_natLandName \/
      c = CL_natLorName \/
      c = CL_natXorName \/
      c = CL_natShiftLeftName \/
      c = CL_natShiftRightName)
Proof
  gen_tac >> simp [CL_Cached_NatBinOp_ofNameQ_eq] >>
  rpt (IF_CASES_TAC >> simp [])
QED
