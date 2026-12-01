Theory CL3_Model_NatSem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1
  CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1
  CLT_Verify_Denote CL3_Verify_EnvGuards_1 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_NatSem_1 CL3_Model_NatSem_2 CL3_Model_NatSem_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natOpV_sub  Model_NatSem.lean:359 *)
Theorem CL_Model_natOpV_sub:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natSubName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a - b)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> strip_tac >> gen_tac >> strip_tac >> gen_tac >>
  `MEM CL_natSubName CL_natOpNames` by simp [CL_natOpNames_def] >>
  `CL_natSubName <> CL_natPredName /\ CL_natSubName <> CL_natAddName`
    by simp [CL_natSubName_def, CL_natPredName_def, CL_natAddName_def, CL_Str_11] >>
  `CL_natOpGuard env CL_natSubName /\
   EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natSubName)`
    by (qpat_x_assum `CL_Model_NatOps L env m phi`
        (mp_tac o REWRITE_RULE [CL_Model_NatOps_def]) >>
        disch_then (qspec_then `CL_natSubName` mp_tac) >> simp [] >>
        disch_then (qspec_then `ci` mp_tac) >> simp []) >>
  `CL_natLitSupported env` by (drule CL_natOpGuard_inv >> simp []) >>
  `?cp. CL_Env_findQ env CL_natPredName = SOME cp /\
        (CL_ConstantInfo_toConstantVal cp).levelParams = []`
    by (irule CL_natOpDepsOk_inv >> qexists_tac `CL_natSubName` >>
        simp [CL_natOpDeps_def]) >>
  `?cc. CL_Env_findQ env CL_natSubName = SOME cc /\
        (CL_ConstantInfo_toConstantVal cc).levelParams = []`
    by (irule CL_natOpDepsOk_inv >> qexists_tac `CL_natSubName` >>
        simp [CL_natOpDeps_def]) >>
  drule_then strip_assume_tac CL_natLitSupported_inv >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natSubName []) = SOME (m CL_natSubName phi)`
    by (irule CL_Model_denote_levelless_const >>
        simp [CL_ConstantInfo_toConstantVal_def] >>
        first_assum (fn th => if is_eq (concl th) then (irule_at Any th >> simp [CL_ConstantInfo_toConstantVal_def]) else NO_TAC)) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natPredName []) = SOME (m CL_natPredName phi)`
    by (irule CL_Model_denote_levelless_const >>
        simp [CL_ConstantInfo_toConstantVal_def] >>
        first_assum (fn th => if is_eq (concl th) then (irule_at Any th >> simp [CL_ConstantInfo_toConstantVal_def]) else NO_TAC)) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natZeroName []) = SOME (m CL_natZeroName phi)`
    by (irule CL_Model_denote_levelless_const >>
        simp [CL_ConstantInfo_toConstantVal_def] >>
        first_assum (fn th => if is_eq (concl th) then (irule_at Any th >> simp [CL_ConstantInfo_toConstantVal_def]) else NO_TAC)) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natSuccName []) = SOME (m CL_natSuccName phi)`
    by (irule CL_Model_denote_levelless_const >>
        simp [CL_ConstantInfo_toConstantVal_def] >>
        first_assum (fn th => if is_eq (concl th) then (irule_at Any th >> simp [CL_ConstantInfo_toConstantVal_def]) else NO_TAC)) >>
  `!n x y. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
              CL_Semantics_interp L rho (m n phi)`
    by (rpt gen_tac >>
        qspec_then `L` mp_tac CL_Model_acval_interp_closed >> simp [] >>
        disch_then (qspecl_then [`env`, `m`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`n`, `phi`, `CL_Semantics_cons y (CL_Semantics_cons x rho)`, `rho`] ACCEPT_TAC)) >>
  `!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
              (CL_Semantics_interp L rho (m CL_natName phi))`
    by (gen_tac >> qspec_then `L` mp_tac CL_Model_natLit_mem >> simp [] >>
        disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`rho`, `n`] ACCEPT_TAC)) >>
  `!eq L1 R x y. MEM eq (CL_natOpEquations 0 CL_natSubName) ==>
       CL_Verify_denote m env phi 2 (FST eq) = SOME L1 ==>
       CL_Verify_denote m env phi 2 (SND eq) = SOME R ==>
       L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) L1 =
       CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) R`
    by (rpt strip_tac >>
        qspec_then `L` mp_tac CL_Model_natEq_value >>
        impl_tac >- gvs [] >>
        disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >>
        impl_tac >- gvs [] >> impl_tac >- gvs [] >>
        disch_then (qspec_then `CL_natSubName` mp_tac) >>
        impl_tac >- gvs [] >>
        disch_then (qspec_then `ci` mp_tac) >>
        impl_tac >- gvs [] >>
        disch_then (qspec_then `eq` mp_tac) >>
        impl_tac >- gvs [] >>
        disch_then (qspecl_then [`L1`, `R`] mp_tac) >>
        impl_tac >- gvs [] >> impl_tac >- gvs [] >>
        disch_then (qspecl_then [`rho`, `x`, `y`] mp_tac) >> simp []) >>
  `!x. L.Mem (x) (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi)) (x)) (CL_Semantics_interp L rho (m CL_natZeroName phi)) = x`
    by (rpt strip_tac >>
        qpat_x_assum `!eq L1 R x y. _` (qspecl_then
          [`(CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natSubName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_const CL_natZeroName []),
             CL_Expr_fvar 0 (CL_Expr_const CL_natName []))`,
           `CL_Term_Term_app (CL_Term_Term_app (m CL_natSubName phi) (CL_Term_Term_bvar 1)) (m CL_natZeroName phi)`,
           `CL_Term_Term_bvar 1`, `x`, `CL_Semantics_interp L rho (CL_Model_natLit L env m phi 0)`] mp_tac) >>
        simp [CL_natOpEquations_def, CL_Verify_denote_app, CL_Verify_denote_fvar,
            CL_Semantics_interp_def, CL_Semantics_cons_def, REWRITE_RULE [GSYM ONE]
              (Q.INST [`i` |-> `0`] (SPEC_ALL (CONJUNCT2 CL_Semantics_cons_def)))]) >>
  `!x y. L.Mem (x) (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       L.Mem (y) (CL_Semantics_interp L rho (m CL_natName phi)) ==> CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi)) (x)) (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi)) (y)) = CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPredName phi)) (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSubName phi)) (x)) (y))`
    by (rpt strip_tac >>
        qpat_x_assum `!eq L1 R x y. _` (qspecl_then
          [`(CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natSubName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName []))),
             CL_Expr_app (CL_Expr_const CL_natPredName []) (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natSubName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName []))))`,
           `CL_Term_Term_app (CL_Term_Term_app (m CL_natSubName phi) (CL_Term_Term_bvar 1)) (CL_Term_Term_app (m CL_natSuccName phi) (CL_Term_Term_bvar 0))`,
           `CL_Term_Term_app (m CL_natPredName phi) (CL_Term_Term_app (CL_Term_Term_app (m CL_natSubName phi) (CL_Term_Term_bvar 1)) (CL_Term_Term_bvar 0))`, `x`, `y`] mp_tac) >>
        simp [CL_natOpEquations_def, CL_Verify_denote_app, CL_Verify_denote_fvar,
            CL_Semantics_interp_def, CL_Semantics_cons_def, REWRITE_RULE [GSYM ONE]
              (Q.INST [`i` |-> `0`] (SPEC_ALL (CONJUNCT2 CL_Semantics_cons_def)))]) >>
  `!a. CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPredName phi))
           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)) =
       CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a - 1))`
    by (gen_tac >> qspec_then `L` mp_tac CL_Model_natOpV_pred >> simp [] >>
        disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp [] >>
        disch_then (qspec_then `cp` mp_tac) >> simp [] >>
        disch_then (qspecl_then [`rho`, `a`] ACCEPT_TAC)) >>
  `CL_Model_natLit L env m phi 0 = m CL_natZeroName phi`
    by (qspec_then `L` mp_tac CL_Model_natLit_zero >> simp [] >>
        disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp []) >>
  `!b. CL_Model_natLit L env m phi (SUC b) =
       CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi b)`
    by (qspec_then `L` mp_tac CL_Model_natLit_succ >> simp [] >>
        disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp [GSYM ADD1]) >>
  `!a b:num. a - SUC b = a - b - 1` by decide_tac >>
  gen_tac >> Induct_on `b` >> simp [CL_Semantics_interp_def]
QED
