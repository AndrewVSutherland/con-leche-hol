Theory CL3_Model_BasisBlocks_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_TrustAxioms CL_Verify_Denote_1 CLT_Kernel_PropWhen
  CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_EnvPreds CLT_SetTheory_Derive_Omega
  CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Basis_Nat CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT3_Kernel_Inductives_StructParts CLT_Verify_Denote_Pinned CLT_Semantics_Tower_TowerKit CLT_SetTheory_Basic
  CLT_SetModel_Value CLT_Kernel_Level CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty
  CLT_Verify_EnvWF CLT_Verify_Level CLT_Model_Currency CLT_SetModel_Ops CLT_Verify_Denote
  CLT_Kernel_Basis_Builder CLT_SetTheory_Derive_TypeU CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2
  CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7
  CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12
  CL3_Model_BasisLfp_13 CL3_Model_BasisLfp_14 CL3_Model_BasisLfp_15 CL3_Model_BasisLfp_16
  CL3_SetTheory_Derive_Univ_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2
  CL3_Semantics_BasisOk_3 CL3_Model_BasisTypeOk_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
  CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Model_Env_EnvModel_1
  CL3_Semantics_BasisType_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_SetTheory_Basic_1
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisBlocks_1
  CL3_Model_BasisBlocks_2 CLT_Prelude CLT3_Prelude CL_EvalLemmas CLT3_Kernel_Inductives_Positivity CLT_Model_Env_Laws CLT_Verify_Denote_VClosed CLT_Semantics_WellDenoted CLT_SetTheory_Basic
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
val _ = computeLib.add_funs [CL_Char_ofNatAux_eq_compute];

Theorem natSucc_name_facts[local]:
  CL_ConstantInfo_name CL_natSuccA = CL_natSuccName /\
  CL_natSuccName <> CL_natName /\ CL_natSuccName <> CL_natZeroName /\
  CL_natName <> CL_natSuccName /\ CL_natZeroName <> CL_natSuccName /\
  ~CL_natOpName CL_natSuccName /\ CL_eqName <> CL_natSuccName /\
  MEM CL_natName CL_reservedBasisNames /\ MEM CL_natZeroName CL_reservedBasisNames /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natName)).levelParams =
    (CL_ConstantInfo_toConstantVal CL_natI).levelParams /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natZeroName)).levelParams =
    (CL_ConstantInfo_toConstantVal CL_natZeroA).levelParams
Proof
  EVAL_TAC
QED

Theorem natSucc_pins[local]:
  CL_Verify_pinnedStructT CL_natName psi = SOME (CL_Term_Term_const CL_Term_BConst_nat []) /\
  CL_Verify_pinnedStructT CL_natZeroName psi = SOME (CL_Term_Term_const CL_Term_BConst_natZero []) /\
  CL_Verify_pinnedStructT CL_natSuccName psi = SOME (CL_Term_Term_const CL_Term_BConst_natSucc [])
Proof
  EVAL_TAC
QED

Theorem natSucc_new_lookups[local]:
  CL_Env_findQ <|consts := CL_natSuccA :: env.consts; tables := env.tables|> CL_natName =
    CL_Env_findQ env CL_natName /\
  CL_Env_findQ <|consts := CL_natSuccA :: env.consts; tables := env.tables|> CL_natZeroName =
    CL_Env_findQ env CL_natZeroName /\
  CL_Env_findQ <|consts := CL_natSuccA :: env.consts; tables := env.tables|> CL_natSuccName = SOME CL_natSuccA
Proof
  `<|consts := env.consts; tables := env.tables|> = env`
    by simp [CL_Env_component_equality] >>
  asm_simp_tac (srw_ss()) [CL_Env_findQ_cons, natSucc_name_facts]
QED

Theorem natSucc_small_index[local]:
  j < 2 <=> j = 0 \/ j = 1
Proof
  decide_tac
QED

Theorem natSucc_lfp_shape[local]:
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).k = 1 /\
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).N = 1 /\
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).names = [CL_natName] /\
  CL_Model_LfpDatum_member (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName) 0 = CL_natName /\
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).nctors 0 = 2 /\
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).ctorName 0 j =
     (if j = 0 then CL_natZeroName else CL_natSuccName) /\
  (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName).ids 0 psi = []
Proof
  simp [CL_Model_natLfp_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def] >> EVAL_TAC
QED

Theorem natSucc_ctor_shapes[local]:
  CL_nestCanonCrest [CL_natName] [] 0 (CL_ConstantInfo_toConstantVal CL_natZeroA).type =
    SOME (CL_Expr_fvar 0 (CL_Expr_sort CL_Level_zero)) /\
  CL_nestCanonCrest [CL_natName] [] 0 (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
    SOME (CL_Expr_forallE (CL_Expr_fvar 0 (CL_Expr_sort CL_Level_zero))
                         (CL_Expr_fvar 0 (CL_Expr_sort CL_Level_zero))) /\
  ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal CL_natZeroA).type /\
  ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal CL_natSuccA).type /\
  CL_Expr_stripPis 0 (CL_ConstantInfo_toConstantVal CL_natZeroA).type = SOME ([], CL_Expr_const CL_natName []) /\
  CL_Expr_stripPis 1 (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
    SOME ([CL_Expr_const CL_natName []], CL_Expr_const CL_natName [])
Proof
  EVAL_TAC
QED

Theorem natSucc_constants[local]:
  CL_natZeroA = CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_natZeroA) 0 0 CL_natName /\
  CL_natSuccA = CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_natSuccA) 0 1 CL_natName /\
  CL_natI = CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_natI)
    <| eta := F; all := [CL_natName]; nparams := 0; nIdx := 0;
       ctors := [CL_natZeroName; CL_natSuccName]; neverZero := T |>
Proof
  EVAL_TAC
QED

Theorem natSucc_params[local]:
  (CL_ConstantInfo_toConstantVal CL_natZeroA).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal CL_natSuccA).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal CL_natI).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal CL_natI).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
Proof
  EVAL_TAC
QED

val natSucc_lookups_tac =
  rpt (qpat_x_assum `CL_Env_findQ _ _ = SOME CL_natZeroA` (assume_tac o ONCE_REWRITE_RULE [natSucc_constants]) ORELSE
       qpat_x_assum `CL_Env_findQ _ _ = SOME CL_natSuccA` (assume_tac o ONCE_REWRITE_RULE [natSucc_constants]) ORELSE
       qpat_x_assum `CL_Env_findQ _ _ = SOME CL_natI` (assume_tac o ONCE_REWRITE_RULE [natSucc_constants]));

Theorem natSucc_stored[local]:
  CL_SetTheory L /\ CL_Env_findQ ee CL_natName = SOME CL_natI /\
  CL_Env_findQ ee CL_natZeroName = SOME CL_natZeroA /\ CL_Env_findQ ee CL_natSuccName = SOME CL_natSuccA ==>
  CL_Model_LfpStored L ee (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName)
Proof
  strip_tac >> natSucc_lookups_tac >>
  simp [CL_Model_natLfp_def] >> irule CL_Model_lfp0_stored_of >>
  simp [natSucc_small_index] >> rw [] >> simp []
QED

Theorem natSucc_reads[local]:
  CL_SetTheory L /\ CL_Env_findQ ee CL_natName = SOME CL_natI ==>
  CL_Model_LfpReads L av ee (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName)
Proof
  strip_tac >> natSucc_lookups_tac >> simp [CL_Model_natLfp_def] >> irule CL_Model_lfp0_reads >>
  simp [natSucc_params, CL_Verify_denote_sort, CL_Level_eval_def]
QED

Theorem natSucc_ctorReads[local]:
  CL_SetTheory L /\ CL_Env_findQ ee CL_natName = SOME CL_natI /\
  CL_Env_findQ ee CL_natZeroName = SOME CL_natZeroA /\ CL_Env_findQ ee CL_natSuccName = SOME CL_natSuccA ==>
  CL_Model_LfpCtorReads L av ee (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName)
Proof
  strip_tac >> natSucc_lookups_tac >> simp [CL_Model_natLfp_def] >> irule CL_Model_lfp0_ctorReads >>
  simp [natSucc_small_index] >> rw [] >>
  simp [natSucc_params, natSucc_ctor_shapes, CL_Expr_nestOcc_def, CL_Model_natFlds_def,
        CL_Verify_denote_forallE, CL_Verify_denote_fvar, CL_Expr_instantiate1_def,
        CL_Semantics_mkPisAV_def]
QED

Theorem natSucc_caps[local]:
  CL_SetTheory L /\ CL_Env_findQ ee CL_natName = SOME CL_natI /\
  CL_Env_findQ ee CL_natZeroName = SOME CL_natZeroA /\ CL_Env_findQ ee CL_natSuccName = SOME CL_natSuccA ==>
  CL_Model_LfpCaps L ee (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName)
Proof
  strip_tac >> natSucc_lookups_tac >> simp [CL_Model_natLfp_def] >> irule CL_Model_lfp0_caps >>
  simp [natSucc_small_index] >> rw [] >>
  simp [natSucc_params, natSucc_ctor_shapes, CL_structPsAt_def] >>
  qexists_tac `[]` >> EVAL_TAC
QED

Theorem natSucc_ctorEntries[local]:
  CL_Model_ctorEntry CL_natName CL_natZeroA =
    SOME (CL_ConstantInfo_toConstantVal CL_natZeroA, (0,0)) /\
  CL_Model_ctorEntry CL_natName CL_natSuccA =
    SOME (CL_ConstantInfo_toConstantVal CL_natSuccA, (0,1))
Proof
  EVAL_TAC
QED

Theorem natSucc_own[local]:
  CL_Env_findQ ee CL_natName = SOME CL_natI /\
  CL_Env_findQ ee CL_natZeroName = SOME CL_natZeroA /\ CL_Env_findQ ee CL_natSuccName = SOME CL_natSuccA ==>
  CL_Model_LfpOwn ee (CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName)
Proof
  strip_tac >>
  qpat_x_assum `CL_Env_findQ _ _ = SOME CL_natI` (assume_tac o ONCE_REWRITE_RULE [natSucc_constants]) >>
  irule CL_Model_lfpOwn_one >>
  simp [natSucc_lfp_shape, CL_Model_ctorLook_def, CL_List_filterMap_def,
        natSucc_ctorEntries, CL_Model_nestPick_def, natSucc_params] >>
  rpt conj_tac >> simp [natSucc_small_index] >> rw [] >>
  simp [natSucc_params, natSucc_ctor_shapes, CL_Expr_mkAppN_def] >>
  qexists_tac `CL_natName` >> simp [GSYM natSucc_constants]
QED

Theorem natSucc_distinct[local]:
  CL_natSuccA <> CL_ConstantInfo_indInfo cv caps /\
  CL_natSuccA <> CL_ConstantInfo_defnInfo cv v hint /\
  CL_natSuccA <> CL_ConstantInfo_axiomInfo cv /\
  CL_natSuccA <> CL_ConstantInfo_recInfo cv mI rP isK rules
Proof
  simp [CL_natSuccA_def]
QED

Theorem natSucc_head[local]:
  IS_SOME (CL_Model_ctorEntry CC CL_natSuccA) ==> CC = CL_natName
Proof
  ONCE_REWRITE_TAC [natSucc_constants] >>
  simp [CL_Model_ctorEntry_def, natSucc_ctor_shapes, CL_Expr_getAppFn_def] >>
  Cases_on `CC = CL_natName` >> simp []
QED

Theorem natSucc_with_leaves[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env CL_natName = SOME CL_natI /\
  CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
  (!psi. CL_Verify_acvalWith m CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc []) CL_natName psi =
     CL_Term_Term_const CL_Term_BConst_nat []) /\
  (!psi. CL_Verify_acvalWith m CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc []) CL_natZeroName psi =
     CL_Term_Term_const CL_Term_BConst_natZero []) /\
  (!psi. CL_Verify_acvalWith m CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc []) CL_natSuccName psi =
     CL_Term_Term_const CL_Term_BConst_natSucc [])
Proof
  strip_tac >> simp [CL_Verify_acvalWith_def, natSucc_name_facts] >>
  conj_tac >>
  first_assum (fn h => qspecl_then [`env`, `m`] mp_tac (MATCH_MP CL_Model_EnvModel_acval_pinned h)) >>
  (impl_tac >- simp []) >>
  FIRST [disch_then (qspecl_then [`CL_natName`, `CL_natI`] mp_tac) >>
           simp [natSucc_name_facts, natSucc_pins] >> NO_TAC,
         disch_then (qspecl_then [`CL_natZeroName`, `CL_natZeroA`] mp_tac) >>
           simp [natSucc_name_facts, natSucc_pins]]
QED

Theorem natSucc_consHead[local]:
  CL_EnvWF <|consts := CL_natSuccA :: env.consts; tables := env.tables|> ==>
  CL_Model_ConsHead env CL_natSuccA (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])
Proof
  strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  simp [natSucc_name_facts, natSucc_pins, natSucc_distinct, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def] >> EVAL_TAC
QED

val natSucc_target = `<|consts := CL_natSuccA :: env.consts; tables := env.tables|>`;
val natSucc_A = `\_. CL_Term_Term_const CL_Term_BConst_natSucc []`;
val natSucc_av = `CL_Verify_acvalWith (FST mp) CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])`;

fun natSucc_from_model th cs =
  first_assum (fn h => qspecl_then cs mp_tac (MATCH_MP th h)) >>
  (impl_tac >- simp []);

(* Lean: ConLeche.Model.extendNatSucc  Model_BasisBlocks.lean:333 *)
Theorem CL_Model_extendNatSucc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_natName = SOME CL_natI ==>
       CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
       CL_Env_findQ env CL_natSuccName = NONE ==>
       CL_EnvWF <| consts := (CL_natSuccA :: env.consts) ; tables := env.tables |> ==>
       CL_Model_CoverTo L env mp [CL_natName]
         <| consts := (CL_natSuccA :: env.consts) ; tables := env.tables |>
         [])
Proof
  rpt strip_tac >>
  `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` by simp [] >>
  `!psi. CL_Verify_denote (CL_Verify_acvalWith (FST mp) CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])) <|consts := CL_natSuccA :: env.consts; tables := env.tables|> psi 0
            (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
           SOME (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                                 (CL_Term_Term_const CL_Term_BConst_nat []))`
    by (natSucc_from_model CL_Model_denote_natSuccA_type [`env`, `FST mp`] >>
        disch_then (qspec_then natSucc_A mp_tac) >> simp [natSucc_name_facts]) >>
  `(!psi. (CL_Verify_acvalWith (FST mp) CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])) CL_natName psi = CL_Term_Term_const CL_Term_BConst_nat []) /\
   (!psi. (CL_Verify_acvalWith (FST mp) CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])) CL_natZeroName psi = CL_Term_Term_const CL_Term_BConst_natZero []) /\
   (!psi. (CL_Verify_acvalWith (FST mp) CL_natSuccName (\_. CL_Term_Term_const CL_Term_BConst_natSucc [])) CL_natSuccName psi = CL_Term_Term_const CL_Term_BConst_natSucc [])`
    by (qpat_assum `CL_SetTheory L` (fn hs =>
        qpat_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
        qpat_assum `CL_Env_findQ env CL_natName = SOME CL_natI` (fn hn =>
        qpat_assum `CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA` (fn hz =>
          ACCEPT_TAC (MATCH_MP (GEN_ALL natSucc_with_leaves) (LIST_CONJ [hs,hm,hn,hz]))))))) >>
  qspec_then `env` strip_assume_tac (GEN_ALL natSucc_new_lookups) >>
  natSucc_from_model CL_Model_coverTo_addLfp [`env`, natSucc_target, `mp`] >>
  disch_then (qspecl_then [`[CL_natName]`, `[CL_natName]`, `[]`, natSucc_av] mp_tac) >>
  impl_tac
  >- (natSucc_from_model CL_Model_coverA_cons [`env`, `mp`] >>
      disch_then (qspecl_then [`CL_natSuccA`, natSucc_A, `[CL_natName]`, `[CL_natName]`] mp_tac) >>
      simp [natSucc_name_facts, natSucc_distinct] >>
      impl_tac
      >- (natSucc_from_model CL_Model_declStep_preserves_of_basis_cons_gen [`env`, `mp`] >>
          disch_then (qspecl_then [`CL_natSuccA`, natSucc_A] mp_tac) >>
          simp [natSucc_name_facts, natSucc_distinct, natSucc_consHead, CL_Semantics_WellDenoted_def,
                CL_Model_natSuccA_reading_eq, CL_Model_WellDenotedTy_bconst_type] >>
          (impl_tac >- simp [CL_Semantics_interp_def, CL_Semantics_bval_mem_type]) >>
          (impl_tac >- (simp [CL_Model_NatHeads_def] >> rpt strip_tac >>
             simp [CL_Semantics_interp_def, CL_SetModel_bval_def,
                   CL_SetTheory_natzero_mem, CL_SetModel_natSuccV_mem, CL_SetTheory_IsTy_omega])) >>
          (impl_tac >- (natSucc_from_model CL_Model_recRules_cons_fresh [`env`, `mp`] >>
             disch_then (qspecl_then [`CL_natSuccA`, natSucc_A] mp_tac) >>
             simp [natSucc_name_facts, natSucc_distinct])) >>
          simp []) >>
      (impl_tac >- (rpt strip_tac >> drule natSucc_head >> simp [])) >>
      simp []) >>
  disch_then (qspec_then `CL_Model_natLfp L CL_natName CL_natZeroName CL_natSuccName` mp_tac) >>
  simp [natSucc_lfp_shape, natSucc_stored, natSucc_reads, natSucc_ctorReads, natSucc_caps, natSucc_own] >>
  impl_tac
  >- (irule CL_Model_natLfp_clause >>
      simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_SetTheory_natzero_def]) >>
  simp [natSucc_lfp_shape, DECIDE ``!n:num. n < 1 <=> n = 0``] >>
  (impl_tac >- (ONCE_REWRITE_TAC [natSucc_constants] >> simp [])) >>
  simp []
QED
