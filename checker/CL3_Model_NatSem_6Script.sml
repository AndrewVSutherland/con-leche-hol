Theory CL3_Model_NatSem_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1
  CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1
  CLT_Verify_Denote CL3_Verify_EnvGuards_1 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL_Semantics_Interp_1 CL_EvalLemmas
  CL3_Model_NatSem_1 CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pow_syntax[local]:
  MEM CL_natPowName CL_natOpNames /\
  MEM CL_natPowName (CL_natOpDeps CL_natPowName) /\
  MEM CL_natMulName (CL_natOpDeps CL_natPowName) /\
  MEM ((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_const CL_natZeroName [])), (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_const CL_natZeroName []))) (CL_natOpEquations 0 CL_natPowName) /\
  MEM ((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))), (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))) (CL_Expr_fvar 0 (CL_Expr_const CL_natName [])))) (CL_natOpEquations 0 CL_natPowName)
Proof
  simp [CL_natOpNames_def, CL_natOpDeps_def, CL_natOpEquations_def,
        CL_natPredName_def, CL_natAddName_def, CL_natSubName_def, CL_natMulName_def,
        CL_natPowName_def, CL_Str_11]
QED

Theorem pow_denote_const[local]:
  (?ci. CL_Env_findQ env n = SOME ci /\
        (CL_ConstantInfo_toConstantVal ci).levelParams = []) ==>
  CL_Verify_denote m env phi d (CL_Expr_const n []) = SOME (m n phi)
Proof
  metis_tac [CL_Model_denote_levelless_const]
QED

Theorem pow_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  PURE_REWRITE_TAC [ONE, CL_Semantics_cons_def] >> REFL_TAC
QED


(* Lean: ConLeche.Model.natOpV_pow  Model_NatSem.lean:599 *)
Theorem CL_Model_natOpV_pow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natPowName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPowName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a ** b)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  `CL_natOpGuard env CL_natPowName /\
   EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natPowName)` by
    (qpat_x_assum `CL_Model_NatOps L env m phi` mp_tac >>
     simp [CL_Model_NatOps_def] >>
     disch_then (qspecl_then [`CL_natPowName`] mp_tac) >>
     simp [pow_syntax] >> disch_then (qspec_then `ci` mp_tac) >> simp []) >>
  `CL_natLitSupported env` by metis_tac [CL_natOpGuard_inv] >>
  drule CL_natOpDepsOk_inv >>
  disch_then (fn th =>
    mp_tac (Q.SPEC `CL_natPowName` th) >> mp_tac (Q.SPEC `CL_natMulName` th)) >>
  simp [pow_syntax] >> ntac 2 strip_tac >>
  drule CL_natLitSupported_inv >> strip_tac >>
  `!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
             (CL_Semantics_interp L rho (m CL_natName phi))` by
    metis_tac [CL_Model_natLit_mem] >>
  `CL_Model_natLit L env m phi 0 = m CL_natZeroName phi` by
    metis_tac [CL_Model_natLit_zero] >>
  `!n x y. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
           CL_Semantics_interp L rho (m n phi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natPowName []) = SOME (m CL_natPowName phi)` by
    (irule pow_denote_const >> simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natMulName []) = SOME (m CL_natMulName phi)` by
    (irule pow_denote_const >> simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natZeroName []) = SOME (m CL_natZeroName phi)` by
    (irule pow_denote_const >> simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote m env phi 2 (CL_Expr_const CL_natSuccName []) = SOME (m CL_natSuccName phi)` by
    (irule pow_denote_const >> simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  `!eq. MEM eq (CL_natOpEquations 0 CL_natPowName) ==>
        !l r. CL_Verify_denote m env phi 2 (FST eq) = SOME l ==>
              CL_Verify_denote m env phi 2 (SND eq) = SOME r ==>
              !rho x y. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                    L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                    CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) l =
                    CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) r` by
    (qpat_x_assum `CL_SetTheory L` (fn hL =>
     qpat_x_assum `CL_Model_EnvModel L env m` (fn hm =>
     qpat_x_assum `CL_Model_NatOps L env m phi` (fn hops =>
     qpat_x_assum `CL_Env_findQ env CL_natPowName = SOME _` (fn hf =>
       let val h = MP (MP (Q.SPECL [`env`,`phi`,`m`]
                         (MP (ISPEC (rand (concl hL)) CL_Model_natEq_value) hL)) hm) hops
           val hc = MP (Q.SPEC `CL_natPowName` h) (CONJUNCT1 pow_syntax)
       in ACCEPT_TAC (MP (SPEC (rand (rand (concl hf))) hc) hf) end))))) >>
  `L.Mem (CL_Semantics_interp L rho (m CL_natZeroName phi))
         (CL_Semantics_interp L rho (m CL_natName phi))` by metis_tac [] >>
  `!x. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPowName phi)) x)
         (CL_Semantics_interp L rho (m CL_natZeroName phi)) =
       CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
         (CL_Semantics_interp L rho (m CL_natZeroName phi))` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `!eq. MEM eq (CL_natOpEquations 0 CL_natPowName) ==> _`
       (qspec_then `((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_const CL_natZeroName [])), (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_const CL_natZeroName [])))` mp_tac) >>
     simp [pow_syntax] >> disch_then (qspecl_then [`(CL_Term_Term_app (CL_Term_Term_app (m CL_natPowName phi) (CL_Term_Term_bvar 1)) (m CL_natZeroName phi))`,`(CL_Term_Term_app (m CL_natSuccName phi) (m CL_natZeroName phi))`] mp_tac) >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [`rho`, `x`, `CL_Semantics_interp L rho (m CL_natZeroName phi)`] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def, pow_cons_one]) >>
  `!x y. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
         L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPowName phi)) x)
           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi)) y) =
       CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
           (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPowName phi)) x) y)) x` by
    (rpt gen_tac >> rpt disch_tac >>
     qpat_x_assum `!eq. MEM eq (CL_natOpEquations 0 CL_natPowName) ==> _`
       (qspec_then `((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))), (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natPowName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))))` mp_tac) >>
     simp [pow_syntax] >> disch_then (qspecl_then [`(CL_Term_Term_app (CL_Term_Term_app (m CL_natPowName phi) (CL_Term_Term_bvar 1)) (CL_Term_Term_app (m CL_natSuccName phi) (CL_Term_Term_bvar 0)))`,`(CL_Term_Term_app (CL_Term_Term_app (m CL_natMulName phi) (CL_Term_Term_app (CL_Term_Term_app (m CL_natPowName phi) (CL_Term_Term_bvar 1)) (CL_Term_Term_bvar 0))) (CL_Term_Term_bvar 1))`] mp_tac) >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [`rho`, `x`, `y`] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def, pow_cons_one]) >>
  `!a b. CL_SetTheory_app L
           (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
             (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
           (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
         CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a * b))` by
    metis_tac [CL_Model_natOpV_mul] >>
  `!b. CL_Semantics_interp L rho (CL_Model_natLit L env m phi (SUC b)) =
       CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
         (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b))` by
    (gen_tac >> `CL_Model_natLit L env m phi (SUC b) =
       CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi b)` by
       metis_tac [CL_Model_natLit_succ, ADD1] >> simp [CL_Semantics_interp_app]) >>
  gen_tac >> Induct_on `b`
  >- (PURE_REWRITE_TAC [EXP, ONE] >> simp [])
  >> `a ** SUC b = a ** b * a` by simp [EXP, MULT_COMM]
  >> simp []
QED
