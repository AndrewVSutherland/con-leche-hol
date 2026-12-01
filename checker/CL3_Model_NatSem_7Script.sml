Theory CL3_Model_NatSem_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_CoreDefs CL_Semantics_Interp_1 CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1 CLT3_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1 CLT_Verify_Denote CL3_Verify_EnvGuards_1
  CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_NatSem_1 CL3_Model_NatSem_2
  CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Character conversion facts from the T2 evaluation helpers. *)
Theorem CL_Char_toNat_ofNatAux[local]:
  !n. n < 55296 \/ 57343 < n /\ n < 1114112 ==> CL_Char_toNat (CL_Char_ofNatAux n) = n
Proof
  rw [] >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []
QED

Theorem CL_Char_toNat_ofNat[local]:
  !n. CL_Char_toNat (CL_Char_ofNat n) = if n < 55296 \/ 57343 < n /\ n < 1114112 then n else 0
Proof
  rw [CL_Char_ofNat_def] >> gvs [] >> simp [CL_Char_toNat_ofNatAux]
QED

Theorem CL_Char_ofNat_11[local]:
  !m n. (m < 55296 \/ 57343 < m /\ m < 1114112) /\ (n < 55296 \/ 57343 < n /\ n < 1114112) ==>
        (CL_Char_ofNat m = CL_Char_ofNat n <=> m = n)
Proof
  rpt gen_tac >> disch_then (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  eq_tac >> simp [] >> disch_tac >>
  ‘CL_Char_toNat (CL_Char_ofNat m) = m /\ CL_Char_toNat (CL_Char_ofNat n) = n’ by asm_simp_tac std_ss
    [CL_Char_toNat_ofNat] >>
  metis_tac []
QED

Theorem beq_str_injective[local]:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  Induct >> Cases_on ‘t’ >> fs [CL_Str_def] >> rw [] >>
  ‘ORD h < 256 /\ ORD h' < 256’ by simp [ORD_BOUND] >>
  simp [CL_Char_ofNat_11, ORD_11]
QED

val beq_equation_tac =
  simp [CL_natOpEquations_def, CL_natBeqName_def, CL_natPredName_def,
        CL_natAddName_def, CL_natSubName_def, CL_natMulName_def,
        CL_natPowName_def, beq_str_injective] >> EVAL_TAC;

Theorem beq_cons_one[local]:
  !x rho. CL_Semantics_cons x rho 1 = rho 0
Proof
  ONCE_REWRITE_TAC [ONE] >> REWRITE_TAC [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.natOpV_beq  Model_NatSem.lean:724 *)
Theorem CL_Model_natOpV_beq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natBeqName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (m (if a = b then CL_boolTrueName else CL_boolFalseName) phi))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  gen_tac >> disch_tac >>
  ‘MEM CL_natBeqName CL_natOpNames’ by simp [CL_natOpNames_def] >>
  ‘CL_natOpGuard env CL_natBeqName /\
   EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natBeqName)’ by
    (qpat_x_assum ‘CL_Model_NatOps _ _ _ _’ mp_tac >>
     simp [CL_Model_NatOps_def] >>
     disch_then (qspec_then ‘CL_natBeqName’ mp_tac) >>
     simp [] >> disch_then (qspec_then ‘ci’ mp_tac) >> simp []) >>
  drule CL_natOpGuard_inv >> simp [] >> strip_tac >>
  ‘MEM CL_natBeqName (CL_natOpDeps CL_natBeqName)’ by
    (irule CL_mem_natOpDeps_self >> simp []) >>
  drule CL_natOpDepsOk_inv >> disch_then (qspec_then ‘CL_natBeqName’ mp_tac) >>
  simp [] >> strip_tac >>
  drule CL_natLitSupported_inv >> strip_tac >>
  ‘CL_Verify_denote m env phi 2 (CL_Expr_const CL_natBeqName []) = SOME (m CL_natBeqName phi)’ by
    (irule CL_Model_denote_levelless_const >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Verify_denote m env phi 2 (CL_Expr_const CL_natZeroName []) = SOME (m CL_natZeroName phi)’ by
    (irule CL_Model_denote_levelless_const >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Verify_denote m env phi 2 (CL_Expr_const CL_natSuccName []) = SOME (m CL_natSuccName phi)’ by
    (irule CL_Model_denote_levelless_const >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Verify_denote m env phi 2 (CL_Expr_const CL_boolTrueName []) = SOME (m CL_boolTrueName phi)’ by
    (irule CL_Model_denote_levelless_const >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Verify_denote m env phi 2 (CL_Expr_const CL_boolFalseName []) = SOME (m CL_boolFalseName phi)’ by
    (irule CL_Model_denote_levelless_const >>
     metis_tac [CL_ConstantInfo_toConstantVal_def]) >>
  gen_tac >>
  ‘!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
              (CL_Semantics_interp L rho (m CL_natName phi))’ by
    metis_tac [CL_Model_natLit_mem] >>
  ‘CL_Model_natLit L env m phi 0 = m CL_natZeroName phi’ by
    metis_tac [CL_Model_natLit_zero] >>
  ‘!n. CL_Model_natLit L env m phi (SUC n) =
       CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)’ by
    (simp [ADD1] >> metis_tac [CL_Model_natLit_succ]) >>
  ‘L.Mem (CL_Semantics_interp L rho (m CL_natZeroName phi))
          (CL_Semantics_interp L rho (m CL_natName phi))’ by
    (qpat_x_assum ‘!n. L.Mem _ _’ (qspec_then ‘0’ mp_tac) >> simp []) >>
  ‘!n x y. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
           CL_Semantics_interp L rho (m n phi)’ by
    metis_tac [CL_Model_acval_interp_closed] >>
  (* Specialize equation soundness to Nat.beq at this environment. *)
  ‘!eq L1 R. MEM eq (CL_natOpEquations 0 CL_natBeqName) ==>
     CL_Verify_denote m env phi 2 (FST eq) = SOME L1 ==>
     CL_Verify_denote m env phi 2 (SND eq) = SOME R ==>
     !x y. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
           L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
           CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) L1 =
           CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) R’ by
    metis_tac [CL_Model_natEq_value] >>
  (* The four equations on interpreted zero and successor values. *)
  ‘(CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi))
    (CL_Semantics_interp L rho (m CL_natZeroName phi))) (CL_Semantics_interp L rho (m CL_natZeroName
    phi))) =
     (CL_Semantics_interp L rho (m CL_boolTrueName phi))’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!eq L1 R. _’ (qspec_then ‘((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBeqName [])
       (CL_Expr_const CL_natZeroName [])) (CL_Expr_const CL_natZeroName [])), (CL_Expr_const
       CL_boolTrueName []))’ mp_tac) >>
     impl_tac >- beq_equation_tac >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [‘(CL_Semantics_interp L rho (m CL_natZeroName phi))’, ‘(CL_Semantics_interp
       L rho (m CL_natZeroName phi))’] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
           beq_cons_one, CL_Semantics_cons_def]) >>
  ‘!y. L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
     (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi))
       (CL_Semantics_interp L rho (m CL_natZeroName phi))) (CL_SetTheory_app L (CL_Semantics_interp L rho
       (m CL_natSuccName phi)) y)) =
     (CL_Semantics_interp L rho (m CL_boolFalseName phi))’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!eq L1 R. _’ (qspec_then ‘((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBeqName [])
       (CL_Expr_const CL_natZeroName [])) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1
       (CL_Expr_const CL_natName [])))), (CL_Expr_const CL_boolFalseName []))’ mp_tac) >>
     impl_tac >- beq_equation_tac >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [‘(CL_Semantics_interp L rho (m CL_natZeroName phi))’, ‘y’] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
           beq_cons_one, CL_Semantics_cons_def]) >>
  ‘!x. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
     (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi))
       (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi)) x)) (CL_Semantics_interp L
       rho (m CL_natZeroName phi))) =
     (CL_Semantics_interp L rho (m CL_boolFalseName phi))’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!eq L1 R. _’ (qspec_then ‘((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBeqName [])
       (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))))
       (CL_Expr_const CL_natZeroName [])), (CL_Expr_const CL_boolFalseName []))’ mp_tac) >>
     impl_tac >- beq_equation_tac >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [‘x’, ‘(CL_Semantics_interp L rho (m CL_natZeroName phi))’] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
           beq_cons_one, CL_Semantics_cons_def]) >>
  ‘!x y. L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
     L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
     (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi))
       (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi)) x)) (CL_SetTheory_app L
       (CL_Semantics_interp L rho (m CL_natSuccName phi)) y)) =
     (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natBeqName phi)) x) y)’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!eq L1 R. _’ (qspec_then ‘((CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBeqName [])
       (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))))
       (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])))),
       (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBeqName []) (CL_Expr_fvar 0 (CL_Expr_const
       CL_natName []))) (CL_Expr_fvar 1 (CL_Expr_const CL_natName []))))’ mp_tac) >>
     impl_tac >- beq_equation_tac >>
     simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
     disch_then (qspecl_then [‘x’, ‘y’] mp_tac) >>
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
           beq_cons_one, CL_Semantics_cons_def]) >>
  Induct_on ‘a’ >> Cases_on ‘b’ >>
  simp [CL_Semantics_interp_app]
QED
