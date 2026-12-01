Theory CL3_Model_BasisEq_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Eq CLT_SetTheory_Core CLT_SetModel_Ops CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_Pt CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote CLT_Kernel_Basis_Builder
  CL_SetModel_Ops_3 CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_SetTheory_Derive_TypeU CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_EqTower_1 CL3_Semantics_EqTower_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisEq_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem basis_eq_name:
  CL_ConstantInfo_name CL_eqI = CL_eqName
Proof
  simp [CL_eqI_def, CL_eqA_def, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

Theorem basis_eq_levels:
  (CL_ConstantInfo_toConstantVal CL_eqI).levelParams = [CL_uN]
Proof
  simp [CL_eqI_def, CL_eqA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

Theorem basis_eq_checks:
  ~CL_natOpName CL_eqName /\ CL_eqName <> CL_natName /\
  CL_eqName <> CL_natZeroName /\ CL_eqName <> CL_natSuccName /\
  (!psi. CL_Verify_pinnedStructT CL_eqName psi = NONE)
Proof
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  gen_tac >> EVAL_TAC
QED


fun basis_rule th args =
  qspec_then ‘L’ mp_tac th >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘env’, ‘mp’] mp_tac) >>
  (impl_tac >- simp []) >>
  disch_then (qspecl_then args mp_tac);

(* Lean: ConLeche.Model.extendEq  Model_BasisEq.lean:205 *)
Theorem CL_Model_extendEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_eqName = NONE ==>
       CL_EnvWF <| consts := (CL_eqI :: env.consts) ; tables := env.tables |> ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L <| consts := (CL_eqI :: env.consts) ; tables := env.tables |> (FST mp') /\
           CL_Model_EnvModelM L <| consts := (CL_eqI :: env.consts) ; tables := env.tables |> (FST mp')
             (SND mp')) /\
          FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_eqI) CL_Semantics_eqValT /\
          CL_Model_CoverRel L env <| consts := (CL_eqI :: env.consts) ; tables := env.tables |> (FST mp)
            (FST mp') /\
          (CL_Model_LfpCover L env (SND mp) [] ==>
           CL_Model_LfpCover L <| consts := (CL_eqI :: env.consts) ; tables := env.tables |> (SND mp')
             [CL_eqName])))
Proof
  rpt strip_tac >>
  basis_rule CL_Model_coverA_pend [‘CL_eqI’, ‘CL_Semantics_eqValT’, ‘[]’] >>
  simp [basis_eq_name] >>
  impl_tac >- (
    basis_rule CL_Model_declStep_preserves_of_basis_cons_eqrow
      [‘CL_eqI’, ‘CL_Semantics_eqValT’] >>
    simp [basis_eq_name, basis_eq_levels, basis_eq_checks,
          CL_Model_denote_eqA_type, CL_Model_eqValT_congr,
          CL_Model_eqValT_wellDenoted, CL_Model_eqTy_wellDenoted] >>
    rpt (impl_tac >- (
      FIRST [
        simp [CL_eqI_def] >> NO_TAC,
        irule CL_Model_ConsHead_ofBasis >>
          simp [basis_eq_name, basis_eq_checks, CL_pinnedInfo_def, CL_Semantics_eqValT_closed] >>
          simp [CL_eqI_def] >> NO_TAC,
        simp [CL_Model_eqTy_interp, CL_Model_eqValT_mem] >> NO_TAC,
        rpt strip_tac >> irule CL_Model_eqLaw_of_tower >>
          simp [GSYM basis_eq_name, CL_Env_findQ_cons_self, CL_Verify_acvalWith_self]
      ])) >> simp [basis_eq_name]) >>
  simp [CL_eqI_def]
QED

Theorem basis_refl_name:
  CL_ConstantInfo_name CL_eqReflA = CL_eqReflName
Proof
  simp [CL_eqReflA_def, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

Theorem basis_refl_levels:
  (CL_ConstantInfo_toConstantVal CL_eqReflA).levelParams = [CL_uN]
Proof
  simp [CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

Theorem basis_refl_checks:
  ~CL_natOpName CL_eqReflName /\ CL_eqReflName <> CL_natName /\
  CL_eqReflName <> CL_natZeroName /\ CL_eqReflName <> CL_natSuccName /\
  CL_eqName <> CL_eqReflName /\ CL_eqReflName <> CL_eqName /\
  (!psi. CL_Verify_pinnedStructT CL_eqReflName psi = NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> EVAL_TAC
QED

Theorem basis_strip_two:
  !ty1 ty2 body.
    CL_Expr_stripPis 2 (CL_Expr_forallE ty1 (CL_Expr_forallE ty2 body)) =
    SOME ([ty1; ty2], body)
Proof
  PURE_REWRITE_TAC [TWO, ONE, CL_Expr_stripPis_def] >> simp []
QED

Theorem basis_refl_head:
  !env cv nPc nF iT.
    CL_eqReflA = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
    !CC. IS_SOME (CL_Model_ctorEntry CC CL_eqReflA) ==>
      MEM CC [CL_eqName] \/
      (?cv1 caps. CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv1 caps) /\
                  caps.all = [])
Proof
  simp [CL_eqReflA_def, CL_Model_ctorEntry_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_cnst_def, basis_strip_two, CL_Expr_getAppFn_def] >>
  rpt strip_tac >> Cases_on ‘CL_eqName = CC’ >> gvs []
QED

(* Lean: ConLeche.Model.extendEqRefl  Model_BasisEq.lean:243 *)
Theorem CL_Model_extendEqRefl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
       (!(psi:CL_Name -> num). FST mp CL_eqName psi = CL_Semantics_eqValT psi) ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_eqReflA) = NONE ==>
       CL_EnvWF <| consts := (CL_eqReflA :: env.consts) ; tables := env.tables |> ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L <| consts := (CL_eqReflA :: env.consts) ; tables := env.tables |> (FST mp') /\
           CL_Model_EnvModelM L <| consts := (CL_eqReflA :: env.consts) ; tables := env.tables |> (FST mp')
             (SND mp')) /\
          FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_eqReflA) CL_Semantics_eqReflValT /\
          CL_Model_CoverRel L env <| consts := (CL_eqReflA :: env.consts) ; tables := env.tables |> (FST mp)
            (FST mp') /\
          (CL_Model_LfpCover L env (SND mp) [CL_eqName] ==>
           CL_Model_LfpCover L <| consts := (CL_eqReflA :: env.consts) ; tables := env.tables |> (SND mp')
             [CL_eqName])))
Proof
  rpt strip_tac >> fs [basis_refl_name] >>
  ‘!psi. CL_Verify_denote
           (CL_Verify_acvalWith (FST mp) CL_eqReflName
             CL_Semantics_eqReflValT)
           <|consts := CL_eqReflA :: env.consts; tables := env.tables|>
           psi 0 (CL_ConstantInfo_toConstantVal CL_eqReflA).type =
           SOME (CL_Model_eqReflTy psi)’ by (
    gen_tac >>
    qspecl_then [‘env’, ‘FST mp’] mp_tac
      (UNDISCH (Q.SPEC ‘L’ CL_Model_denote_eqReflTy)) >>
    simp [] >> disch_then (qspecl_then [‘CL_Semantics_eqReflValT’, ‘CL_eqReflA’, ‘psi’] mp_tac) >>
    simp [basis_refl_name, basis_refl_checks]) >>
  basis_rule CL_Model_coverA_cons
    [‘CL_eqReflA’, ‘CL_Semantics_eqReflValT’, ‘[CL_eqName]’, ‘[CL_eqName]’] >>
  simp [basis_refl_name] >>
  impl_tac >- simp [CL_eqReflA_def] >>
  impl_tac >- (
    basis_rule CL_Model_declStep_preserves_of_basis_cons
      [‘CL_eqReflA’, ‘CL_Semantics_eqReflValT’] >>
    simp [basis_refl_name, basis_refl_checks, basis_refl_levels,
          CL_Model_eqReflValT_congr, CL_Model_eqReflValT_wellDenoted,
          CL_Model_WellDenotedTy_def, CL_Model_eqReflTy_data,
          CL_SetModel_IsTy_piV, CL_Model_eqReflValT_mem] >>
    rpt (impl_tac >- (
      FIRST [
        simp [CL_eqReflA_def] >> NO_TAC,
        irule CL_Model_ConsHead_ofBasis >>
          simp [basis_refl_name, basis_refl_checks, CL_pinnedInfo_def, CL_Semantics_eqReflValT_closed] >>
          simp [CL_eqReflA_def] >> NO_TAC
      ])) >> simp []) >>
  (impl_tac >- metis_tac [basis_refl_head, MEM]) >> simp []
QED
