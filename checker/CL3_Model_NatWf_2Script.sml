Theory CL3_Model_NatWf_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CL3_Model_Env_Laws_1 CL3_Model_NatSem_1 CL3_Model_NatSem_2 CLT_Verify_Denote
  CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6 CL3_Model_NatSem_7
  CL3_Model_NatSem_8 CL3_Semantics_DivModEval_1 CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatWf_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
Theorem natwf2_divmod_step[local]:
  !a b:num. 0 < b /\ b <= a ==>
    a DIV b = (a - b) DIV b + 1 /\ a MOD b = (a - b) MOD b
Proof
  rpt strip_tac
  >> ‘a = (a - b) + b’ by decide_tac
  >> POP_ASSUM (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])))
  >> simp [ADD_DIV_RWT,DIVMOD_ID,ADD_MODULUS_LEFT]
QED

Theorem natwf2_ascii_inj[local]:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  ‘!ch. CL_Char_toNat (CL_Char_ofNat (ORD ch)) = ORD ch’ by
    (gen_tac >> ‘ORD ch < 55296’ by (mp_tac (Q.SPEC ‘ch’ ORD_BOUND) >> decide_tac)
     >> simp [CL_Char_ofNat_def]
     >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp [])
  >> Induct >> Cases_on ‘t’ >> gvs [CL_Str_def] >> metis_tac [ORD_11]
QED

Theorem natwf2_divmod_ind[local]:
  !(L:'V CL_SetTheory_ops) vall lit c.
    CL_SetTheory L /\ (c = CL_natDivName \/ c = CL_natModName) /\
    lit 0 = vall CL_natZeroName /\
    (!n. lit (n + 1) = CL_SetTheory_app L (vall CL_natSuccName) (lit n)) /\
    (!a b. CL_Semantics_DivModClausesV L vall c (lit a) (lit b)) /\
    (!a b. CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natSubName) (lit a)) (lit b) = lit (a - b)) /\
    (!a b. CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) (lit a)) (lit b) =
      vall (if a <= b then CL_boolTrueName else CL_boolFalseName)) ==>
    !a b. CL_SetTheory_app L (CL_SetTheory_app L (vall c) (lit a)) (lit b) =
      lit (if c = CL_natDivName then a DIV b else a MOD b)
Proof
  rpt gen_tac >> disch_then
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac strip_assume_tac))
  >> completeInduct_on ‘a’ >> gen_tac
  >> qspecl_then [‘L’] mp_tac CL_Semantics_divModClausesV_divmod
  >> impl_tac >- ((first_assum ACCEPT_TAC))
  >> disch_then (qspecl_then [‘vall’,‘c’,‘lit a’,‘lit b’] mp_tac)
  >> impl_tac >- ((first_assum ACCEPT_TAC))
  >> impl_tac >- metis_tac []
  >> strip_tac
  >> ‘CL_SetTheory_app L (vall CL_natSuccName) (vall CL_natZeroName) = lit 1’ by
       (qpat_x_assum ‘!n. lit (n + 1) = _’ (qspec_then ‘0’ mp_tac) >> simp [])
  >> qpat_assum ‘!a b. CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) _) _ = _’
       (qspecl_then [‘1’,‘b’] assume_tac)
  >> qpat_x_assum ‘!a b. CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natBleName) _) _ = _’
       (qspecl_then [‘b’,‘a’] assume_tac)
  >> Cases_on ‘b = 0’
  >- ((Cases_on ‘c = CL_natDivName’ >> gvs [] >> metis_tac []))
  >> Cases_on ‘b <= a’
  >- (‘1 <= b’ by decide_tac
      >> ‘a - b < a’ by decide_tac
      >> ‘0 < b’ by decide_tac
      >> qpat_x_assum ‘!m. m < a ==> _’ (qspec_then ‘a - b’ mp_tac)
      >> impl_tac >- ((first_assum ACCEPT_TAC))
      >> disch_then (qspec_then ‘b’ assume_tac)
      >> qspecl_then [‘a’,‘b’] mp_tac natwf2_divmod_step
      >> impl_tac >- simp []
      >> strip_tac
      >> qpat_x_assum ‘!n. lit (n + 1) = _’ (qspec_then ‘(a - b) DIV b’ assume_tac)
      >> qpat_x_assum ‘!a b. CL_SetTheory_app L (CL_SetTheory_app L (vall CL_natSubName) _) _ = _’
           (qspecl_then [‘a’,‘b’] assume_tac)
      >> (Cases_on ‘c = CL_natDivName’ >> gvs [] >> metis_tac []))
  >> ‘a < b’ by decide_tac
  >> (Cases_on ‘c = CL_natDivName’ >> gvs [LESS_DIV_EQ_ZERO, LESS_MOD] >> metis_tac [])
QED


(* Lean: ConLeche.Model.natOpV_divmod  Model_NatWf.lean:282 *)
Theorem CL_Model_natOpV_divmod:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       CL_Model_DivMod L env m phi ==>
       (!(c:CL_Name).
          c = CL_natDivName \/ c = CL_natModName ==>
          (!(ci:CL_ConstantInfo).
             CL_Env_findQ env c = SOME ci ==>
             (!(rho:num -> 'V) (a:num) (b:num).
                CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_Semantics_interp L rho (m c phi))
                     (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
                  CL_Semantics_interp L rho
                    (CL_Model_natLit L env m phi (if c = CL_natDivName then a DIV b else a MOD b))))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 4 disch_tac
  >> gen_tac >> disch_tac >> gen_tac >> disch_tac
  >> ‘MEM c CL_natDivModNames’ by
       (qpat_x_assum ‘c = _ \/ c = _’ strip_assume_tac >> simp [CL_natDivModNames_def])
  >> ‘MEM CL_natSubName (CL_natOpDeps c) /\ MEM CL_natBleName (CL_natOpDeps c)’ by
       (qpat_x_assum ‘c = _ \/ c = _’ strip_assume_tac >>
        simp [CL_natOpDeps_def, CL_natPredName_def, CL_natAddName_def,
              CL_natSubName_def, CL_natMulName_def, CL_natPowName_def,
              CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def,
              CL_natModName_def, natwf2_ascii_inj])
  >> qpat_x_assum ‘CL_Model_DivMod _ _ _ _’ (mp_tac o REWRITE_RULE [CL_Model_DivMod_def])
  >> disch_then (qspec_then ‘c’ mp_tac) >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then ‘ci’ mp_tac) >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> ‘CL_natLitSupported env’ by metis_tac [CL_natOpGuard_inv]
  >> ‘?ci. CL_Env_findQ env CL_natSubName = SOME ci’ by metis_tac [CL_natOpDepsOk_inv]
  >> ‘?ci. CL_Env_findQ env CL_natBleName = SOME ci’ by metis_tac [CL_natOpDepsOk_inv]
  >> gen_tac
  >> qspecl_then [‘L’, ‘\n. CL_Semantics_interp L rho (m n phi)’,
                  ‘\a. CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)’, ‘c’]
       (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) natwf2_divmod_ind
  >> impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac
      >- simp [CL_Model_natLit_def, CL_Verify_natLitT_def]
      >- (gen_tac >> ‘CL_Model_natLit L env m phi (n + 1) =
           CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)’ by
            metis_tac [CL_Model_natLit_succ] >> asm_rewrite_tac [CL_Semantics_interp_def])
      >- (rpt gen_tac >>
          qpat_x_assum ‘!rho x y. _ ==> _ ==> CL_Semantics_DivModClausesV _ _ _ _ _’
            (qspecl_then [‘rho’,
              ‘CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)’,
              ‘CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)’] mp_tac) >>
          impl_tac >- metis_tac [CL_Model_natLit_mem] >>
          impl_tac >- metis_tac [CL_Model_natLit_mem] >>
          disch_then ACCEPT_TAC)
      >- metis_tac [CL_Model_natOpV_sub]
      >> metis_tac [CL_Model_natOpV_ble])
  >> disch_then ACCEPT_TAC
QED
