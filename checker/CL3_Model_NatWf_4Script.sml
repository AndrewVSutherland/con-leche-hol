Theory CL3_Model_NatWf_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CL3_Model_Env_Laws_1 CL3_Model_NatSem_1 CL3_Model_NatSem_2
  CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6 CL3_Model_NatSem_7
  CL3_Model_NatSem_8 CL3_Semantics_DivModEval_1 CL3_Verify_EnvGuards_1 CL3_PinGen_Certs_1 CL3_PinGen_Certs_2
  CL3_PinGen_Certs_3 CL3_PinGen_Certs_4 CL3_PinGen_Certs_5 CL3_PinGen_Certs_6 CL3_PinGen_Certs_7
  CL3_PinGen_Certs_8 CL3_PinGen_Certs_9 CL3_PinGen_Certs_10 CL3_Kernel_CoreDefs_1 CL3_Model_NatWf_1
  CL3_Model_NatWf_2 CL3_Model_NatWf_3 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* Specialise the model laws to the fixed environment and the required head. *)
fun apply_premises n th =
  if n = 0 then assume_tac th
  else first_assum (fn hyp => apply_premises (n - 1) (MP th hyp));

fun model_rule th n tail =
  first_assum (fn st =>
    apply_premises n (Q.SPECL [`env`, `phi`, `m`] (MATCH_MP th st))) >> tail;

fun divmod_head name =
  qpat_assum `CL_Model_DivMod _ _ _ _`
    (mp_tac o Q.SPEC name o REWRITE_RULE [CL_Model_DivMod_def]) >>
  impl_tac >- simp [CL_natDivModNames_def] >>
  disch_then (qspec_then `ci` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  (`CL_natLitSupported env` by metis_tac [CL_natOpGuard_inv]);

val nat_deps_eval =
  SIMP_CONV (srw_ss())
    [CL_natOpDeps_def, CL_natPredName_def, CL_natAddName_def,
     CL_natSubName_def, CL_natMulName_def, CL_natPowName_def,
     CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def,
     CL_natModName_def, CL_natGcdName_def, CL_natLandName_def,
     CL_natLorName_def, CL_natXorName_def, CL_Str_11];

fun dep_lookup head dep k =
  qpat_assum `EVERY (CL_natOpPinnedOk _) (CL_natOpDeps _)`
    (fn pins =>
      let
        val deps = MP (Q.SPECL [`env`, head] CL_natOpDepsOk_inv) pins
        val rule = Q.SPEC dep deps
      in
        mp_tac (MP rule (EQT_ELIM (nat_deps_eval (lhand (concl rule)))))
      end) >> disch_then (qx_choose_then k strip_assume_tac);

fun value_rule th n ci =
  model_rule th n
    (qpat_x_assum `!ci:CL_ConstantInfo. _`
       (fn rule => apply_premises 1 (Q.SPEC ci rule)));

fun lit_clauses th =
  qpat_assum `!rho x y. _ ==> _ ==> CL_Semantics_DivModClausesV _ _ _ _ _`
    (qspecl_then [`rho`,
       `CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)`,
       `CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)`]
       (fn rule => apply_premises 2 rule)) >>
  model_rule th 1
    (qpat_x_assum `!rho x y. CL_Semantics_DivModClausesV _ _ _ _ _ ==> _`
       (qspecl_then [`rho`,
         `CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)`,
         `CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)`]
         (fn rule => apply_premises 1 rule)));

(* Lean: ConLeche.Model.natOpV_lor  Model_NatWf.lean:574 *)
Theorem CL_Model_natOpV_lor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natLorName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLorName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (CL_Nat_lor a b)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rpt (disch_tac >> rpt gen_tac) >>
  divmod_head `CL_natLorName` >>
  dep_lookup `CL_natLorName` `CL_natBleName` `ciBle` >>
  dep_lookup `CL_natLorName` `CL_natAddName` `ciAdd` >>
  dep_lookup `CL_natLorName` `CL_natMulName` `ciMul` >>
  dep_lookup `CL_natLorName` `CL_natDivName` `ciDiv` >>
  dep_lookup `CL_natLorName` `CL_natModName` `ciMod` >>
  dep_lookup `CL_natLorName` `CL_natSubName` `ciSub` >>
  value_rule CL_Model_natOpV_ble 3 `ciBle` >>
  value_rule CL_Model_natOpV_add 3 `ciAdd` >>
  value_rule CL_Model_natOpV_mul 3 `ciMul` >>
  value_rule CL_Model_natOpV_div 4 `ciDiv` >>
  value_rule CL_Model_natOpV_mod 4 `ciMod` >>
  value_rule CL_Model_natOpV_sub 3 `ciSub` >>
  model_rule CL_Model_natLit_mem 3 ALL_TAC >>
  qid_spec_tac `b` >> qid_spec_tac `a` >> completeInduct_on `a` >>
  rpt gen_tac >>
  qpat_assum `!rho n. L.Mem _ _` (fn th =>
    MAP_EVERY (fn n => assume_tac (Q.SPECL [`rho`, n] th)) [`a`, `b`]) >>
  lit_clauses CL_Model_divModClauses_lor >>
  Cases_on `a = 0`
  >- (qpat_x_assum `(_ ==> _) /\ (_ ==> _)`
        (mp_tac o CONJUNCT2) >>
      simp [CL_PinGen_lorBaseCert]) >>
  `1 <= a` by decide_tac >>
  `a DIV 2 < a` by (irule DIV_LESS >> decide_tac) >>
  qpat_x_assum `!m'. m' < a ==> _`
    (qspec_then `a DIV 2` (fn rule => apply_premises 1 rule)) >>
  qpat_x_assum `(_ ==> _) /\ (_ ==> _)`
    (mp_tac o CONJUNCT1) >>
  impl_tac >- simp [] >>
  disch_then (fn rec_eq =>
    simp [Once rec_eq, Once (Q.SPECL [`a`, `b`] CL_PinGen_lorRecCert)])
QED

(* Lean: ConLeche.Model.natOpV_xor  Model_NatWf.lean:626 *)
Theorem CL_Model_natOpV_xor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natXorName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natXorName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (CL_Nat_xor a b)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rpt (disch_tac >> rpt gen_tac) >>
  divmod_head `CL_natXorName` >>
  dep_lookup `CL_natXorName` `CL_natBleName` `ciBle` >>
  dep_lookup `CL_natXorName` `CL_natAddName` `ciAdd` >>
  dep_lookup `CL_natXorName` `CL_natMulName` `ciMul` >>
  dep_lookup `CL_natXorName` `CL_natDivName` `ciDiv` >>
  dep_lookup `CL_natXorName` `CL_natModName` `ciMod` >>
  value_rule CL_Model_natOpV_ble 3 `ciBle` >>
  value_rule CL_Model_natOpV_add 3 `ciAdd` >>
  value_rule CL_Model_natOpV_mul 3 `ciMul` >>
  value_rule CL_Model_natOpV_div 4 `ciDiv` >>
  value_rule CL_Model_natOpV_mod 4 `ciMod` >>
  model_rule CL_Model_natLit_mem 3 ALL_TAC >>
  qid_spec_tac `b` >> qid_spec_tac `a` >> completeInduct_on `a` >>
  rpt gen_tac >>
  qpat_assum `!rho n. L.Mem _ _` (fn th =>
    MAP_EVERY (fn n => assume_tac (Q.SPECL [`rho`, n] th)) [`a`, `b`]) >>
  lit_clauses CL_Model_divModClauses_xor >>
  Cases_on `a = 0`
  >- (qpat_x_assum `(_ ==> _) /\ (_ ==> _)`
        (mp_tac o CONJUNCT2) >>
      simp [CL_PinGen_xorBaseCert]) >>
  `1 <= a` by decide_tac >>
  `a DIV 2 < a` by (irule DIV_LESS >> decide_tac) >>
  qpat_x_assum `!m'. m' < a ==> _`
    (qspec_then `a DIV 2` (fn rule => apply_premises 1 rule)) >>
  qpat_x_assum `(_ ==> _) /\ (_ ==> _)`
    (mp_tac o CONJUNCT1) >>
  impl_tac >- simp [] >>
  disch_then (fn rec_eq =>
    simp [Once rec_eq, Once (Q.SPECL [`a`, `b`] CL_PinGen_xorRecCert)])
QED
