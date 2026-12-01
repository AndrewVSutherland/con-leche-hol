Theory CL3_Model_Levels_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Verify_Denote CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level CL_Verify_Level_1
  CL_Verify_Level_2 CLT_Verify_Level CL_Verify_InstLevels_1 CL3_Model_Levels_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem levels_acval_scalar[local]:
  !env acval nm f phi psi.
    CL_Model_AcvalParamsAt env acval /\ f (CL_Env_findQ env nm) /\
    ~f NONE /\ (!ci. f (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams) ==>
    acval nm (CL_Level_substFn phi [] []) = acval nm (CL_Level_substFn psi [] [])
Proof
  rpt gen_tac >> strip_tac >> Cases_on `CL_Env_findQ env nm` >> fs [] >>
  `NULL (CL_ConstantInfo_toConstantVal x).levelParams` by metis_tac [] >>
  qpat_x_assum `CL_Model_AcvalParamsAt _ _` mp_tac >>
  simp [CL_Model_AcvalParamsAt_def] >>
  disch_then (qspecl_then [`nm`, `x`] mp_tac) >>
  fs [NULL_EQ]
QED

Theorem levels_acval_one[local]:
  !env acval nm f phi psi.
    CL_Model_AcvalParamsAt env acval /\ f (CL_Env_findQ env nm) /\
    ~f NONE /\ (!ci. f (SOME ci) ==> LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1) ==>
    acval nm (CL_Level_substFn phi (CL_Verify_levelParamsAt env nm) [CL_Level_zero]) =
    acval nm (CL_Level_substFn psi (CL_Verify_levelParamsAt env nm) [CL_Level_zero])
Proof
  rpt gen_tac >> strip_tac >> Cases_on `CL_Env_findQ env nm` >> fs [] >>
  `LENGTH (CL_ConstantInfo_toConstantVal x).levelParams = 1` by metis_tac [] >>
  qpat_x_assum `CL_Model_AcvalParamsAt _ _` mp_tac >>
  simp [CL_Model_AcvalParamsAt_def, CL_Verify_levelParamsAt_def] >>
  disch_then (qspecl_then [`nm`, `x`] mp_tac) >> simp [] >>
  Cases_on `(CL_ConstantInfo_toConstantVal x).levelParams` >> fs [] >>
  disch_then irule >> simp [CL_Level_substFn_def, CL_Level_eval_def]
QED

Theorem levels_listNil_length[local]:
  !ci. CL_listNilTyOk (SOME ci) ==> LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1
Proof
  gen_tac >> Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >>
  simp [CL_listNilTyOk_def] >> Cases_on `t` >> simp []
QED

Theorem levels_listCons_length[local]:
  !ci. CL_listConsTyOk (SOME ci) ==> LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1
Proof
  gen_tac >> Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >>
  simp [CL_listConsTyOk_def] >> Cases_on `t` >> simp []
QED

Theorem levels_natZero_null[local]:
  !ci. CL_natZeroOk (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams
Proof
  Cases >> simp [CL_natZeroOk_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem levels_natSucc_null[local]:
  !ci. CL_natSuccOk (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams
Proof
  Cases >> simp [CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem levels_nat_valuations[local]:
  !env acval phi psi.
    CL_Model_AcvalParamsAt env acval /\ CL_natLitSupported env ==>
    acval CL_natZeroName (CL_Level_substFn phi [] []) = acval CL_natZeroName (CL_Level_substFn psi [] []) /\
    acval CL_natSuccName (CL_Level_substFn phi [] []) = acval CL_natSuccName (CL_Level_substFn psi [] [])
Proof
  rw [CL_natLitSupported_def]
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_natZeroName`, `CL_natZeroOk`, `phi`, `psi`] levels_acval_scalar) >>
      simp [levels_natZero_null, CL_natZeroOk_def])
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_natSuccName`, `CL_natSuccOk`, `phi`, `psi`] levels_acval_scalar) >>
      simp [levels_natSucc_null, CL_natSuccOk_def])
QED

Theorem levels_string_valuations[local]:
  !env acval phi psi.
    CL_Model_AcvalParamsAt env acval /\ CL_strLitSupported env ==>
    acval CL_natZeroName (CL_Level_substFn phi [] []) = acval CL_natZeroName (CL_Level_substFn psi [] []) /\
    acval CL_natSuccName (CL_Level_substFn phi [] []) = acval CL_natSuccName (CL_Level_substFn psi [] []) /\
    acval CL_stringOfListName (CL_Level_substFn phi [] []) = acval CL_stringOfListName (CL_Level_substFn psi [] []) /\
    acval CL_charName (CL_Level_substFn phi [] []) = acval CL_charName (CL_Level_substFn psi [] []) /\
    acval CL_charOfNatName (CL_Level_substFn phi [] []) = acval CL_charOfNatName (CL_Level_substFn psi [] []) /\
    acval CL_listNilName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]) =
    acval CL_listNilName (CL_Level_substFn psi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]) /\
    acval CL_listConsName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero]) =
    acval CL_listConsName (CL_Level_substFn psi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero])
Proof
  rw [CL_strLitSupported_def] >>
  mp_tac (Q.SPECL [`env`, `acval`, `phi`, `psi`] levels_nat_valuations) >>
  impl_tac >- simp [] >> strip_tac >>
  simp [] >>
  rpt conj_tac
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_stringOfListName`, `CL_stringOfListTyOk`, `phi`, `psi`] levels_acval_scalar) >>
    fs [CL_stringOfListTyOk_def])
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_charName`, `CL_charTyOk`, `phi`, `psi`] levels_acval_scalar) >>
    fs [CL_charTyOk_def])
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_charOfNatName`, `CL_charOfNatTyOk`, `phi`, `psi`] levels_acval_scalar) >>
    fs [CL_charOfNatTyOk_def])
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_listNilName`, `CL_listNilTyOk`, `phi`, `psi`] levels_acval_one) >>
    fs [levels_listNil_length, CONJUNCT2 CL_listNilTyOk_def])
  >- (MATCH_MP_TAC (Q.SPECL [`env`, `acval`, `CL_listConsName`, `CL_listConsTyOk`, `phi`, `psi`] levels_acval_one) >>
    fs [levels_listCons_length, CONJUNCT2 CL_listConsTyOk_def])
QED

(* Lean: ConLeche.Model.denote_instLevels  Model_Levels.lean:152 *)
Theorem CL_Model_denote_instLevels:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    (!(ks:CL_Name list) (us:CL_Level list) (phi:CL_Name -> num) (d:num) (e:CL_Expr).
       CL_Verify_denote acval env phi d (CL_Expr_instantiateLevelParams ks us e) =
         CL_Verify_denote acval env (CL_Level_substFn phi ks us) d e)
Proof
  qsuff_tac `!ks us phi acval env psi d e.
    CL_Model_AcvalParamsAt env acval /\ psi = CL_Level_substFn phi ks us ==>
    CL_Verify_denote acval env phi d (CL_Expr_instantiateLevelParams ks us e) =
    CL_Verify_denote acval env psi d e`
  >- metis_tac [] >>
  ntac 3 gen_tac >> ho_match_mp_tac CL_Verify_denote_ind >>
  rpt conj_tac >> rpt strip_tac >>
  gvs [CL_Expr_instantiateLevelParams_def, CL_Verify_denote_def, CL_Level_eval_subst,
       GSYM CL_Expr_instantiateLevelParams_instantiate1]
  >~ [`CL_Env_findQ env n`] >-
   (Cases_on `CL_Env_findQ env n` >> simp [] >> IF_CASES_TAC >> simp [] >>
    qpat_x_assum `CL_Model_AcvalParamsAt _ _` mp_tac >>
    simp [CL_Model_AcvalParamsAt_def] >>
    disch_then (qspecl_then [`n`, `x`] mp_tac) >> simp [] >>
    disch_then irule >> simp [CL_Level_substFn_map_subst])
  >~ [`CL_Verify_natLitT`] >-
   (Cases_on `CL_natLitSupported env` >> simp [] >>
    mp_tac (Q.SPECL [`env`, `acval`, `phi`, `CL_Level_substFn phi ks us`] levels_nat_valuations) >> simp [])
  >~ [`CL_Verify_charListT`] >-
   (Cases_on `CL_strLitSupported env` >> simp [] >>
    mp_tac (Q.SPECL [`env`, `acval`, `phi`, `CL_Level_substFn phi ks us`] levels_string_valuations) >> simp [])
  >> rpt (CASE_TAC >> gvs [])
QED
