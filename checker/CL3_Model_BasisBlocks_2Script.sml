Theory CL3_Model_BasisBlocks_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Nat CLT_Semantics_Interp
  CLT_Verify_Denote_Pinned CLT_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Verify_Level CLT_Model_Currency CLT_SetModel_Ops CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CLT_Kernel_ExprOps CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Model_BasisTypeOk_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
  CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Semantics_BasisType_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_BasisStep_1 CL3_Model_BasisStep_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_BasisBlocks_1 CL_EvalLemmas
  CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed CLT_Kernel_Basis_Builder
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nat_basis_facts[local]:
  CL_ConstantInfo_name CL_natI = CL_natName /\
  CL_ConstantInfo_name CL_natZeroA = CL_natZeroName /\
  CL_pinnedInfo CL_natName = CL_natI /\
  CL_pinnedInfo CL_natZeroName = CL_natZeroA /\
  ~CL_natOpName CL_natName /\ ~CL_natOpName CL_natZeroName /\
  CL_eqName <> CL_natName /\ CL_eqName <> CL_natZeroName /\
  CL_natZeroName <> CL_natName
Proof
  EVAL_TAC >> rpt strip_tac >>
  first_x_assum (mp_tac o AP_TERM “CL_Char_toNat”) >>
  simp [CL_Char_toNat_ofNatAux]
QED

Theorem nat_basis_heads[local]:
  !env m phi L. ~CL_natLitSupported env ==> CL_Model_NatHeads L env m phi
Proof
  simp [CL_Model_NatHeads_def]
QED

fun nat_basis_apply th args =
  qpat_x_assum `CL_SetTheory L` (fn hL =>
  qpat_x_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
  qpat_x_assum `CL_Model_EnvModelM L env (FST mp) (SND mp)` (fn hM =>
    MAP_EVERY assume_tac [hL, hm, hM] >>
    irule (SIMP_RULE bool_ss [nat_basis_facts]
      (Q.SPECL args
        (MATCH_MP (Q.SPECL [`env`,`mp`] (MATCH_MP th hL)) (CONJ hm hM)))))));

(* Lean: ConLeche.Model.extendNat  Model_BasisBlocks.lean:261 *)
Theorem CL_Model_extendNat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_natName = NONE ==>
       ~CL_natLitSupported <| consts := (CL_natI :: env.consts) ; tables := env.tables |> ==>
       CL_EnvWF <| consts := (CL_natI :: env.consts) ; tables := env.tables |> ==>
       CL_Model_CoverTo L env mp [] <| consts := (CL_natI :: env.consts) ; tables := env.tables |>
         [CL_natName])
Proof
  rpt strip_tac >>
  nat_basis_apply CL_Model_coverTo_pend
    [`CL_natI`, `\psi. CL_Term_Term_const CL_Term_BConst_nat []`, `[]`] >>
  simp [CL_natI_def] >> simp [GSYM CL_natI_def] >>
  nat_basis_apply CL_Model_declStep_preserves_of_basis_cons_gen
    [`CL_natI`, `\psi. CL_Term_Term_const CL_Term_BConst_nat []`] >>
  simp [CL_Semantics_WellDenoted_def, nat_basis_heads, CL_Model_denote_natA_type,
        CL_Semantics_interp_def, CL_Model_WellDenotedTy_bconst_type,
        CL_Semantics_bval_mem_type] >>
  rpt conj_tac
  >- simp [CL_natI_def]
  >- (rpt strip_tac >>
      nat_basis_apply CL_Model_recRules_cons_fresh
        [`CL_natI`, `\psi. CL_Term_Term_const CL_Term_BConst_nat []`] >>
      simp [CL_natI_def])
  >- simp [CL_natI_def]
  >- (irule CL_Model_ConsHead_ofBasis >>
      simp [nat_basis_facts, CL_Verify_pinnedStructT_def,
            CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def] >>
      simp [CL_natI_def])
QED

Theorem nat_zero_ctor_entry[local]:
  !n. IS_SOME (CL_Model_ctorEntry n CL_natZeroA) <=> n = CL_natName
Proof
  simp [CL_natZeroA_def, CL_Model_ctorEntry_def, CL_Expr_stripPis_def,
        CL_natT_def, CL_BasisDSL_cnst_def, CL_Expr_getAppFn_def] >>
  gen_tac >> COND_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Model.extendNatZero  Model_BasisBlocks.lean:295 *)
Theorem CL_Model_extendNatZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_natName = SOME CL_natI ==>
       CL_Env_findQ env CL_natZeroName = NONE ==>
       ~CL_natLitSupported <| consts := (CL_natZeroA :: env.consts) ; tables := env.tables |> ==>
       CL_EnvWF <| consts := (CL_natZeroA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          MEM CL_natName ex ==>
          CL_Model_CoverTo L env mp ex <| consts := (CL_natZeroA :: env.consts) ; tables := env.tables |> ex))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn hL =>
    qpat_x_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
      qpat_x_assum `CL_Env_findQ env CL_natName = SOME CL_natI` (fn hN =>
        MAP_EVERY assume_tac [hL, hm, hN] >>
        assume_tac (SIMP_RULE bool_ss [nat_basis_facts]
          (GEN_ALL (MATCH_MP
            (Q.SPECL [`\psi. CL_Term_Term_const CL_Term_BConst_natZero []`, `psi`]
              (MATCH_MP (Q.SPECL [`env`, `FST mp`]
                (MATCH_MP CL_Model_denote_natZeroA_type hL)) hm)) hN)))))) >>
  nat_basis_apply CL_Model_coverTo_cons
    [`CL_natZeroA`, `\psi. CL_Term_Term_const CL_Term_BConst_natZero []`, `ex`] >>
  simp [] >> rpt conj_tac
  >- simp [CL_natZeroA_def]
  >- (simp [nat_zero_ctor_entry] >> metis_tac [])
  >- (nat_basis_apply CL_Model_declStep_preserves_of_basis_cons_gen
        [`CL_natZeroA`, `\psi. CL_Term_Term_const CL_Term_BConst_natZero []`] >>
      simp [CL_Semantics_WellDenoted_def, nat_basis_heads,
            CL_Semantics_interp_def, CL_Model_WellDenotedTy_bconst_type,
            CL_Semantics_bval_mem_type] >>
      rpt conj_tac
      >- simp [CL_natZeroA_def]
      >- (rpt strip_tac >>
          nat_basis_apply CL_Model_recRules_cons_fresh
            [`CL_natZeroA`, `\psi. CL_Term_Term_const CL_Term_BConst_natZero []`] >>
          simp [CL_natZeroA_def])
      >- simp [CL_natZeroA_def]
      >- (irule CL_Model_ConsHead_ofBasis >>
          simp [nat_basis_facts, CL_Verify_pinnedStructT_def,
                CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def] >>
          simp [CL_natZeroA_def]))
QED
