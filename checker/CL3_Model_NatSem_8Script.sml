Theory CL3_Model_NatSem_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Semantics_Interp_1 CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1 CLT3_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1 CLT_Verify_Denote CL3_Verify_EnvGuards_1
  CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_NatSem_1 CL3_Model_NatSem_2
  CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6 CL3_Model_NatSem_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val ble_names = [CL_natBleName_def, CL_natPredName_def, CL_natAddName_def,
                 CL_natSubName_def, CL_natMulName_def, CL_natPowName_def,
                 CL_natBeqName_def, CL_Str_11];

Theorem ble_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  REWRITE_TAC [ONE, CL_Semantics_cons_def]
QED

Theorem ble_equations[local]:
  CL_natOpEquations 0 CL_natBleName =
    [(CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) (CL_Expr_const CL_natZeroName [])) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])), CL_Expr_const CL_boolTrueName []);
     (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName [])))) (CL_Expr_const CL_natZeroName []), CL_Expr_const CL_boolFalseName []);
     (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName [])))) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName []))), CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))]
Proof
  simp (CL_natOpEquations_def :: ble_names)
QED

(* Lean: ConLeche.Model.natOpV_ble  Model_NatSem.lean:918 *)
Theorem CL_Model_natOpV_ble:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natBleName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBleName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (m (if a <= b then CL_boolTrueName else CL_boolFalseName) phi))))
Proof
  rpt strip_tac >>
  `MEM CL_natBleName CL_natOpNames` by simp [CL_natOpNames_def] >>
  `MEM CL_natBleName (CL_natOpDeps CL_natBleName)` by simp (CL_natOpDeps_def :: ble_names) >>
  qpat_x_assum `CL_Model_NatOps L env m phi`
    (mp_tac o Q.SPECL [`CL_natBleName`] o REWRITE_RULE [CL_Model_NatOps_def]) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `ci` mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  drule CL_natOpGuard_inv >> simp [] >> strip_tac >>
  drule CL_natOpDepsOk_inv >>
  disch_then (qspec_then `CL_natBleName` mp_tac) >> simp [] >> strip_tac >>
  drule CL_natLitSupported_inv >> strip_tac >>
  fs [GSYM ADD1, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natBleName []) = SOME (m CL_natBleName phi)` by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natZeroName []) = SOME (m CL_natZeroName phi)` by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natSuccName []) = SOME (m CL_natSuccName phi)` by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_boolTrueName []) = SOME (m CL_boolTrueName phi)` by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_boolFalseName []) = SOME (m CL_boolFalseName phi)` by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  `!x y n. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
           CL_Semantics_interp L rho (m n phi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  `!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
              (CL_Semantics_interp L rho (m CL_natName phi))` by
    metis_tac [CL_Model_natLit_mem] >>
  `CL_Model_natLit L env m phi 0 = m CL_natZeroName phi` by
    metis_tac [CL_Model_natLit_zero] >>
  `!n. CL_Model_natLit L env m phi (SUC n) =
       CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)` by
    metis_tac [CL_Model_natLit_succ, ADD1] >>
  qpat_x_assum `!eq. MEM eq (CL_natOpEquations 0 CL_natBleName) ==> _`
    (fn equations =>
      MAP_EVERY (fn eq =>
        mp_tac (SPEC eq equations) >>
        simp [ble_equations, CL_Verify_denote_app, CL_Verify_denote_fvar] >>
        disch_then (qspec_then `rho` mp_tac) >>
        simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
              CL_Semantics_cons_def, ble_cons_one] >> disch_tac)
      (#1 (listSyntax.dest_list (rhs (concl ble_equations))))) >>
  `L.Mem (CL_Semantics_interp L rho (m CL_natZeroName phi))
         (CL_Semantics_interp L rho (m CL_natName phi))` by metis_tac [] >>
  qid_spec_tac `b` >> Induct_on `a` >-
    (rw [] >> metis_tac []) >>
  gen_tac >> Cases_on `b` >>
  simp [CL_Semantics_interp_app] >> metis_tac []
QED
