Theory CL3_Model_NatWf_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CL3_Model_Env_Laws_1 CL3_Model_NatSem_1 CL3_Model_NatSem_2
  CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6 CL3_Model_NatSem_7
  CL3_Model_NatSem_8 CL3_Semantics_DivModEval_1 CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_PinGen_Certs_1
  CL3_PinGen_Certs_2 CL3_PinGen_Certs_3 CL3_PinGen_Certs_4 CL3_PinGen_Certs_5 CL3_PinGen_Certs_6
  CL3_PinGen_Certs_7 CL3_PinGen_Certs_8 CL3_PinGen_Certs_9 CL3_PinGen_Certs_10 CL3_Model_NatWf_1
  CL3_Model_NatWf_2 CL_EvalLemmas CLT_Verify_Denote
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val natwf_names =
  [CL_natPredName_def, CL_natAddName_def, CL_natSubName_def, CL_natMulName_def,
   CL_natPowName_def, CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def,
   CL_natModName_def, CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
   CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def, CL_Str_11];

(* Specialize a curried theorem, discharging each intervening premise. *)
local
  datatype step = At of term quotation | Prem
  fun specialize asl step th =
    case step of
      At q => Q.SPEC q th
    | Prem =>
        let val a = boolSyntax.dest_imp (concl th) |> #1
            val ath = case List.find (aconv a) asl of
                        SOME h => ASSUME h
                      | NONE => EQT_ELIM (SIMP_CONV (srw_ss())
                          ([CL_natDivModNames_def, CL_natOpDeps_def] @ natwf_names) a)
        in MP th ath end
in
  fun natwf_fact th steps ttac (g as (asl,_)) =
    ttac (List.foldl (fn (st,t) => specialize asl st t) th steps) g
  val at = At
  val prem = Prem
end

fun natwf_op th extras ttac =
  natwf_fact th ([at `L`, prem, at `env`, at `phi`, at `m`, prem, prem, prem] @ extras) ttac

(* Lean: ConLeche.Model.natOpV_div  Model_NatWf.lean:378 *)
Theorem CL_Model_natOpV_div:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natDivName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natDivName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a DIV b)))))
Proof
  rpt strip_tac >>
  natwf_op CL_Model_natOpV_divmod
    [prem, at `CL_natDivName`, prem, at `ci`, prem, at `rho`, at `a`, at `b`]
    (simp o single)
QED

(* Lean: ConLeche.Model.natOpV_mod  Model_NatWf.lean:394 *)
Theorem CL_Model_natOpV_mod:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natModName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a MOD b)))))
Proof
  rpt strip_tac >>
  natwf_op CL_Model_natOpV_divmod
    [prem, at `CL_natModName`, prem, at `ci`, prem, at `rho`, at `a`, at `b`]
    (fn th => mp_tac th >> `CL_natModName <> CL_natDivName` by simp natwf_names >> simp[])
QED

fun natwf_dep name th steps =
  qpat_assum `!n. MEM n (CL_natOpDeps _) ==> ?ci. _` (fn deps =>
    natwf_fact deps [at name, prem] (fn ex =>
      let val hf = CONJUNCT1 (SELECT_RULE ex)
          val ci = rand (rhs (concl hf))
      in assume_tac hf >> natwf_op th (steps @ [at `^ci`, prem, at `rho`]) assume_tac end));

fun natwf_setup name deps =
  rpt (gen_tac ORELSE disch_tac) >>
  natwf_fact (REWRITE_RULE [CL_Model_DivMod_def] (ASSUME
    ``CL_Model_DivMod (L:'V CL_SetTheory_ops) env m phi``))
    [at name, prem, at `ci`, prem] strip_assume_tac >>
  drule_then (assume_tac o CONJUNCT1) CL_natOpGuard_inv >>
  drule_then assume_tac CL_natOpDepsOk_inv >>
  EVERY (map (fn (n,th,steps) => natwf_dep n th steps) deps);

val natwf_ble = (`CL_natBleName`, CL_Model_natOpV_ble, []);
val natwf_add = (`CL_natAddName`, CL_Model_natOpV_add, []);
val natwf_mul = (`CL_natMulName`, CL_Model_natOpV_mul, []);
val natwf_sub = (`CL_natSubName`, CL_Model_natOpV_sub, []);
val natwf_div = (`CL_natDivName`, CL_Model_natOpV_div, [prem]);
val natwf_mod = (`CL_natModName`, CL_Model_natOpV_mod, [prem]);

fun natwf_lit q =
  [QUOTE "CL_Semantics_interp L rho (CL_Model_natLit L env m phi ("] @ q @ [QUOTE "))"];

fun natwf_lit_mem q =
  natwf_fact CL_Model_natLit_mem
    [at `L`, prem, at `env`, at `phi`, at `m`, prem, prem, prem, at `rho`, at q] assume_tac;

fun natwf_clauses th x y ttac =
  natwf_lit_mem x >> natwf_lit_mem y >>
  qpat_assum `!rho x y. _ ==> _ ==> CL_Semantics_DivModClausesV _ _ _ x y`
    (fn h => natwf_fact h [at `rho`, at (natwf_lit x), at (natwf_lit y), prem, prem] assume_tac) >>
  natwf_fact th
    [at `L`, prem, at `env`, at `phi`, at `m`, prem,
     at `rho`, at (natwf_lit x), at (natwf_lit y), prem] ttac;

fun natwf_branch recCase x ttac th =
  qpat_assum `!u v. CL_SetTheory_app L
    (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi)) _) _ = _`
    (fn h => qspecl_then [`1`,x] (fn h1 =>
      SUBGOAL_THEN (lhand (concl (if recCase then CONJUNCT1 th else CONJUNCT2 th)))
        (ttac o MP (if recCase then CONJUNCT1 th else CONJUNCT2 th))
        >- simp [h1]) h);

Theorem natwf_gcd_rec[local]:
  !a b:num. 0 < a ==> gcd a b = gcd (b MOD a) a
Proof
  simp [Once GCD_EFFICIENTLY]
QED

(* Lean: ConLeche.Model.natOpV_gcd  Model_NatWf.lean:410 *)
Theorem CL_Model_natOpV_gcd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natGcdName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natGcdName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (gcd a b)))))
Proof
  natwf_setup `CL_natGcdName` [natwf_ble, natwf_mod] >>
  qid_spec_tac `b` >> completeInduct_on `a` >> rpt strip_tac >>
  Cases_on `a = 0`
  >- (gvs [] >>
      natwf_clauses CL_Model_divModClauses_gcd `0` `b`
        (natwf_branch false `0` (simp o single))) >>
  `0 < a` by decide_tac >> `b MOD a < a` by simp [MOD_LESS] >>
  natwf_clauses CL_Model_divModClauses_gcd `a` `b`
    (natwf_branch true `a` (fn eq =>
      simp [eq] >>
      qpat_assum `!u v. CL_SetTheory_app L
        (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natModName phi)) _) _ = _`
        (simp o single) >>
      qpat_assum `!k:num. k < a ==> _`
        (fn h => natwf_fact h [at `b MOD a`, prem, at `a`] (simp o single)) >>
      metis_tac [natwf_gcd_rec]))
QED

(* Lean: ConLeche.Model.natOpV_shiftLeft  Model_NatWf.lean:443 *)
Theorem CL_Model_natOpV_shiftLeft:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natShiftLeftName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftLeftName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (CL_Nat_shiftLeft a b)))))
Proof
  natwf_setup `CL_natShiftLeftName` [natwf_ble, natwf_sub, natwf_mul] >>
  qid_spec_tac `a` >> Induct_on `b` >> gen_tac
  >- natwf_clauses CL_Model_divModClauses_shiftLeft `a` `0`
       (natwf_branch false `0` (fn eq => simp [eq, CL_Nat_shiftLeft_def])) >>
  rename1 `CL_Nat_shiftLeft a (SUC b)` >>
  natwf_clauses CL_Model_divModClauses_shiftLeft `a` `SUC b`
    (natwf_branch true `SUC b` (fn eq =>
      asm_simp_tac (srw_ss()) [eq, CL_Nat_shiftLeft_def]))
QED

(* Lean: ConLeche.Model.natOpV_shiftRight  Model_NatWf.lean:484 *)
Theorem CL_Model_natOpV_shiftRight:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natShiftRightName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natShiftRightName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (CL_Nat_shiftRight a b)))))
Proof
  natwf_setup `CL_natShiftRightName` [natwf_ble, natwf_sub, natwf_div] >>
  qid_spec_tac `a` >> Induct_on `b` >> gen_tac
  >- natwf_clauses CL_Model_divModClauses_shiftRight `a` `0`
       (natwf_branch false `0` (fn eq => simp [eq, CL_Nat_shiftRight_def])) >>
  rename1 `CL_Nat_shiftRight a (SUC b)` >>
  natwf_clauses CL_Model_divModClauses_shiftRight `a` `SUC b`
    (natwf_branch true `SUC b` (fn eq =>
      asm_simp_tac (srw_ss()) [eq, CL_Nat_shiftRight_def]))
QED

Theorem natwf_land_rec[local]:
  !a b:num. 0 < a ==>
    CL_Nat_land a b = 2 * CL_Nat_land (a DIV 2) (b DIV 2) + (a MOD 2) * (b MOD 2)
Proof
  rpt strip_tac >>
  qspecl_then [`a`, `b`] mp_tac CL_PinGen_landRecCert >> simp []
QED

(* Lean: ConLeche.Model.natOpV_land  Model_NatWf.lean:525 *)
Theorem CL_Model_natOpV_land:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natLandName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natLandName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (CL_Nat_land a b)))))
Proof
  natwf_setup `CL_natLandName` [natwf_ble, natwf_add, natwf_mul, natwf_div, natwf_mod] >>
  qid_spec_tac `b` >> completeInduct_on `a` >> rpt strip_tac >>
  Cases_on `a = 0`
  >- (gvs [] >>
      natwf_clauses CL_Model_divModClauses_land `0` `b`
        (natwf_branch false `0` (fn eq =>
          simp [eq, CL_PinGen_landBaseCert, CL_Model_natLit_def, CL_Verify_natLitT_def]))) >>
  `0 < a` by decide_tac >> `a DIV 2 < a` by simp [DIV_LESS] >>
  qpat_assum `!k:num. k < a ==> _`
    (fn h => natwf_fact h [at `a DIV 2`, prem, at `b DIV 2`] assume_tac) >>
  natwf_clauses CL_Model_divModClauses_land `a` `b`
    (natwf_branch true `a` (fn eq =>
      natwf_fact natwf_land_rec [at `a`, at `b`, prem] (fn recEq =>
        asm_simp_tac (srw_ss()) [eq, recEq])))
QED
