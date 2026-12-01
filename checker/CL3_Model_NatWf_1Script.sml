Theory CL3_Model_NatWf_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Name CLT_Verify_Denote CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Env_Laws_1 CL3_Model_NatSem_1 CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4
  CL3_Model_NatSem_5 CL3_Model_NatSem_6 CL3_Model_NatSem_7 CL3_Model_NatSem_8 CL3_Semantics_DivModEval_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natLit_one  Model_NatWf.lean:40 *)
Theorem CL_Model_natLit_one:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V).
          CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1) =
            CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
              (CL_Semantics_interp L rho (m CL_natZeroName phi))))
Proof
  PURE_REWRITE_TAC [(DECIDE ``1 = SUC 0``), CL_Model_natLit_def, CL_Verify_natLitT_def, CL_Semantics_interp_def] >> simp []
QED

(* Lean: ConLeche.Model.natLit_two  Model_NatWf.lean:46 *)
Theorem CL_Model_natLit_two:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V).
          CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2) =
            CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
                 (CL_Semantics_interp L rho (m CL_natZeroName phi)))))
Proof
  PURE_REWRITE_TAC [(DECIDE ``2 = SUC (SUC 0)``), CL_Model_natLit_def, CL_Verify_natLitT_def, CL_Semantics_interp_def] >> simp []
QED

Theorem CL_NatWf_char_code[local]:
  !n. n < 55296 ==> CL_Char_toNat (CL_Char_ofNat n) = n
Proof
  rw [CL_Char_ofNat_def] >>
  irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []
QED

Theorem CL_NatWf_ord_code[local]:
  !c. CL_Char_toNat (CL_Char_ofNat (ORD c)) = ORD c
Proof
  gen_tac >> irule CL_NatWf_char_code >>
  mp_tac (Q.SPEC `c` ORD_BOUND) >> decide_tac
QED

Theorem CL_NatWf_str_codes[local]:
  !s. MAP CL_Char_toNat (CL_Str s) = MAP ORD s
Proof
  PURE_REWRITE_TAC [CL_Str_def] >> Induct >>
  asm_simp_tac std_ss [MAP, CL_NatWf_ord_code]
QED

Theorem CL_NatWf_str_inj[local]:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  rpt gen_tac >> eq_tac >> simp [] >> disch_tac >>
  `MAP ORD s = MAP ORD t` by metis_tac [CL_NatWf_str_codes] >>
  pop_assum (mp_tac o AP_TERM ``MAP CHR``) >>
  simp [MAP_MAP_o, combinTheory.o_DEF, CHR_ORD, MAP_ID]
QED

Theorem CL_NatWf_dispatch_distinct[local]:
  CL_natShiftLeftName <> CL_natGcdName /\
  CL_natShiftRightName <> CL_natGcdName /\
  CL_natShiftRightName <> CL_natShiftLeftName /\
  CL_natLandName <> CL_natGcdName /\
  CL_natLandName <> CL_natShiftLeftName /\
  CL_natLandName <> CL_natShiftRightName /\
  CL_natLorName <> CL_natGcdName /\
  CL_natLorName <> CL_natShiftLeftName /\
  CL_natLorName <> CL_natShiftRightName /\
  CL_natLorName <> CL_natLandName /\
  CL_natXorName <> CL_natGcdName /\
  CL_natXorName <> CL_natShiftLeftName /\
  CL_natXorName <> CL_natShiftRightName /\
  CL_natXorName <> CL_natLandName /\
  CL_natXorName <> CL_natLorName
Proof
  simp [CL_natGcdName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def,
        CL_natLandName_def, CL_natLorName_def, CL_natXorName_def, CL_NatWf_str_inj] >>
  EVAL_TAC
QED

(* Lean: ConLeche.Model.divModClauses_gcd  Model_NatWf.lean:64 *)
Theorem CL_Model_divModClauses_gcd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi)) CL_natGcdName x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natGcdName phi)) x) y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natGcdName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) y)
                     x))
               x) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natGcdName phi)) x) y = y)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED

(* Lean: ConLeche.Model.divModClauses_shiftLeft  Model_NatWf.lean:87 *)
Theorem CL_Model_divModClauses_shiftLeft:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi))
            CL_natShiftLeftName
            x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             y =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftLeftName phi)) x)
             y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftLeftName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))
                     x))
               (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi)) y)
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             y =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftLeftName phi)) x)
             y =
             x)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED

(* Lean: ConLeche.Model.divModClauses_shiftRight  Model_NatWf.lean:114 *)
Theorem CL_Model_divModClauses_shiftRight:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi))
            CL_natShiftRightName
            x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             y =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftRightName phi)) x)
             y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftRightName phi)) x)
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi)) y)
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             y =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftRightName phi)) x)
             y =
             x)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED

(* Lean: ConLeche.Model.divModClauses_land  Model_NatWf.lean:142 *)
Theorem CL_Model_divModClauses_land:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi)) CL_natLandName x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLandName phi)) x) y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLandName phi))
                           (CL_SetTheory_app L
                              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) x)
                              (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) y)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))))
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) x)
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) y)
                     (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLandName phi)) x) y =
             CL_Semantics_interp L rho (m CL_natZeroName phi))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED

(* Lean: ConLeche.Model.divModClauses_lor  Model_NatWf.lean:183 *)
Theorem CL_Model_divModClauses_lor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi)) CL_natLorName x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLorName phi)) x) y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLorName phi))
                           (CL_SetTheory_app L
                              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) x)
                              (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) y)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))))
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                           (CL_SetTheory_app L
                              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) x)
                              (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) y)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) x)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) y)
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))))) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLorName phi)) x) y = y)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED

(* Lean: ConLeche.Model.divModClauses_xor  Model_NatWf.lean:233 *)
Theorem CL_Model_divModClauses_xor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(rho:num -> 'V) (x:'V) (y:'V).
          CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi)) CL_natXorName x
            y ==>
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolTrueName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natXorName phi)) x) y =
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natXorName phi))
                           (CL_SetTheory_app L
                              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) x)
                              (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi)) y)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))))
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi))
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                           (CL_SetTheory_app L
                              (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) x)
                              (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2))))
                        (CL_SetTheory_app L
                           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) y)
                           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 2)))) /\
          (CL_SetTheory_app L
             (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                (CL_Semantics_interp L rho (CL_Model_natLit L env m phi 1)))
             x =
             CL_Semantics_interp L rho (m CL_boolFalseName phi) ==>
           CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natXorName phi)) x) y = y)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_natLit_one, CL_Model_natLit_two] >>
  qpat_x_assum `CL_Semantics_DivModClausesV _ _ _ _ _` mp_tac >>
  simp [CL_Semantics_DivModClausesV_def, CL_NatWf_dispatch_distinct]
QED
