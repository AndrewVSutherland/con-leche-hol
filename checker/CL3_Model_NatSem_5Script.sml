Theory CL3_Model_NatSem_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1
  CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1
  CLT_Verify_Denote CL3_Verify_EnvGuards_1 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_NatSem_1 CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem mul_names_distinct[local]:
  CL_natMulName <> CL_natPredName /\ CL_natMulName <> CL_natAddName /\
  CL_natMulName <> CL_natSubName
Proof
  simp [CL_natMulName_def, CL_natPredName_def, CL_natAddName_def,
        CL_natSubName_def, CL_Str_11]
QED

Theorem mul_code[local]:
  MEM CL_natMulName CL_natOpNames /\
  CL_natOpDeps CL_natMulName = [CL_natAddName; CL_natMulName] /\
  CL_natOpEquations 0 CL_natMulName = [((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_const CL_natZeroName [])), (CL_Expr_const CL_natZeroName []));
    ((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))), (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natAddName []) (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))))]
Proof
  simp [CL_natOpNames_def, CL_natOpDeps_def, CL_natOpEquations_def,
        mul_names_distinct]
QED

Theorem mul_const_denote[local]:
  (?ci. CL_Env_findQ env n = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = []) ==>
  !d. CL_Verify_denote m env phi d (CL_Expr_const n []) = SOME (m n phi)
Proof
  metis_tac [CL_Model_denote_levelless_const]
QED

Theorem mul_cons_one[local]:
  CL_Semantics_cons y (CL_Semantics_cons x rho) 1 = x
Proof
  ONCE_REWRITE_TAC [numLib.num_CONV “1”] >>
  REWRITE_TAC [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.natOpV_mul  Model_NatSem.lean:479 *)
Theorem CL_Model_natOpV_mul:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natMulName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a * b)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  gen_tac >> disch_tac >> gen_tac >>
  rename1 ‘CL_Env_findQ env CL_natMulName = SOME mul_ci’ >>
  ‘CL_natOpGuard env CL_natMulName /\
     EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natMulName)’ by
    (qpat_x_assum ‘CL_Model_NatOps _ _ _ _’ mp_tac >>
     simp [CL_Model_NatOps_def] >>
     disch_then (qspecl_then [‘CL_natMulName’] mp_tac) >>
     simp [mul_code] >> disch_then (qspec_then ‘mul_ci’ mp_tac) >> simp []) >>
  ‘CL_natLitSupported env’ by metis_tac [CL_natOpGuard_inv] >>
  ‘(?ci. CL_Env_findQ env CL_natAddName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = []) /\
   (?ci. CL_Env_findQ env CL_natMulName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = [])’ by
    (drule CL_natOpDepsOk_inv >> simp [mul_code]) >>
  ‘(!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natAddName []) = SOME (m CL_natAddName phi)) /\
   (!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natMulName []) = SOME (m CL_natMulName phi))’ by
    (conj_tac >> irule mul_const_denote >> simp []) >>
  ‘(!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natZeroName []) = SOME (m CL_natZeroName phi)) /\
   (!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natSuccName []) = SOME (m CL_natSuccName phi))’ by
    (drule CL_natLitSupported_inv >> strip_tac >>
     conj_tac >> irule mul_const_denote >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  ‘!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
             (CL_Semantics_interp L rho (m CL_natName phi))’ by
    (irule CL_Model_natLit_mem >> simp []) >>
  ‘!n r. CL_Semantics_interp L r (m n phi) = CL_Semantics_interp L rho (m n phi)’ by
    (rpt gen_tac >> irule CL_Model_acval_interp_closed >> metis_tac []) >>
  ‘!eq. MEM eq (CL_natOpEquations 0 CL_natMulName) ==>
     !lt rt. CL_Verify_denote m env phi 2 (FST eq) = SOME lt ==>
       CL_Verify_denote m env phi 2 (SND eq) = SOME rt ==>
       !x y. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
             L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
             CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) lt =
             CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) rt’ by
    (qpat_assum ‘CL_SetTheory L’ (fn set =>
     qpat_assum ‘CL_Model_EnvModel L env m’ (fn model =>
     qpat_assum ‘CL_Model_NatOps L env m phi’ (fn ops =>
     qpat_assum ‘CL_Env_findQ env CL_natMulName = SOME mul_ci’ (fn find =>
       let
         val t0 = Q.SPECL [‘env’, ‘phi’, ‘m’] (MATCH_MP CL_Model_natEq_value set)
         val t1 = Q.SPEC ‘CL_natMulName’ (MATCH_MP (MATCH_MP t0 model) ops)
       in
         mp_tac (MATCH_MP (Q.SPEC ‘mul_ci’ (MATCH_MP t1 (CONJUNCT1 mul_code))) find)
       end)))) >> metis_tac []) >>
  qpat_x_assum ‘!eq. MEM eq _ ==> _’ (fn th =>
    let val equations = List.last (CONJUNCTS mul_code) |> concl |> rhs |> listSyntax.dest_list |> fst
    in MAP_EVERY (fn eq => mp_tac (SPEC eq th)) equations end) >>
  simp [mul_code, CL_Verify_denote_app, CL_Verify_denote_fvar,
        CL_Semantics_interp_def, CL_Semantics_cons_def, mul_cons_one] >>
  rpt strip_tac >>
  qpat_x_assum ‘CL_SetTheory L’ (fn th =>
    qpat_x_assum ‘CL_Model_EnvModel L env m’ (fn th2 =>
      MAP_EVERY assume_tac [th, th2] >>
      match_mp_tac (CONV_RULE (REWR_CONV AND_IMP_INTRO) (BETA_RULE (Q.SPECL
        [‘CL_Semantics_interp L rho (m CL_natMulName phi)’, ‘rho’, ‘\(a:num) b. a * b’]
        (MATCH_MP (Q.SPECL [‘env’, ‘phi’, ‘m’] (MATCH_MP CL_Model_natOpV_bin_of_clauses th)) th2)))))) >>
  conj_tac
  >- (‘CL_Model_natLit L env m phi 0 = m CL_natZeroName phi’ by
        simp [CL_Model_natLit_def, CL_Verify_natLitT_def] >>
      qpat_assum ‘!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n)) _’
        (qspec_then ‘0’ (fn th =>
           qpat_assum ‘CL_Model_natLit L env m phi 0 = m CL_natZeroName phi’
             (fn zero => assume_tac (REWRITE_RULE [zero] th)))) >>
      simp [] >> rpt strip_tac >>
      qpat_x_assum ‘!x y. _ ==> _ ==> _ = CL_Semantics_interp L rho (m CL_natZeroName phi)’
        (qspecl_then [‘CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)’,
                     ‘CL_Semantics_interp L rho (m CL_natZeroName phi)’] mp_tac) >> simp []) >>
  rpt strip_tac >>
  ‘CL_SetTheory_app L
      (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natMulName phi))
        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
      (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b))) =
    CL_SetTheory_app L
      (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
        (CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a*b))))
      (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a))’ by
    (qpat_assum ‘!x y. _ ==> _ ==> _ =
                CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi)) _) _’
      (qspecl_then [‘CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)’,
                   ‘CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)’] mp_tac) >> simp []) >>
  pop_assum SUBST1_TAC >>
  ‘a * (b + 1) = a * b + a’ by simp [LEFT_ADD_DISTRIB] >>
  pop_assum SUBST1_TAC >>
  irule CL_Model_natOpV_add >> metis_tac []
QED
