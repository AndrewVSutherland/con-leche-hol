Theory CL3_Model_BasisQuot_26
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Basis CLT3_Kernel_Basis_Quot CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Basis_Builder CLT3_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Basis CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Kernel_PropWhen CLT_Verify_EnvPreds CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CLT_Kernel_Level CL3_Semantics_BasisRules_1
  CL3_Verify_Denote_Pinned_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
  CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
  CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22
  CL3_Model_BasisQuot_23 CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quot_pin_cases_local:
  CL_quotPin CL_QuotKind_type = CL_quotA /\
  CL_quotPin CL_QuotKind_ctor = CL_quotMkA /\
  CL_quotPin CL_QuotKind_lift = CL_quotLiftA /\
  CL_quotPin CL_QuotKind_ind = CL_quotIndA /\
  CL_quotPin CL_QuotKind_sound = CL_quotSoundA
Proof
  simp [CL_quotPin_def, CL_QuotKind_slot_def, CL_BasisKind_decls_def,
        CL_quotBasis_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem quot_first_names_local:
  CL_ConstantInfo_name CL_quotA = CL_quotName /\
  CL_ConstantInfo_name CL_quotMkA = CL_quotMkName
Proof
  simp [CL_quotA_def, CL_quotMkA_def, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

val quot_defs =
  [CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def, CL_quotIndA_def,
   CL_quotSoundA_def, CL_quotRel_def, CL_quotLiftF_def, CL_quotLiftH_def,
   CL_quotIndMotive_def, CL_quotIndMk_def,
   CL_BasisDSL_u_def, CL_BasisDSL_v_def, CL_BasisDSL_prop_def,
   CL_BasisDSL_bv_def, CL_BasisDSL_srt_def, CL_BasisDSL_cnst_def,
   CL_BasisDSL_pi_def, CL_BasisDSL_piI_def, CL_BasisDSL_piA_def,
   CL_BasisDSL_lm_def, CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def,
   CL_BasisDSL_ruleAt_def];

Theorem quot_char_aux_11_local:
  !m n. m < 55296 /\ n < 55296 ==>
    (CL_Char_ofNatAux m = CL_Char_ofNatAux n <=> m = n)
Proof
  rpt strip_tac >> eq_tac >> simp [] >> strip_tac >>
  `CL_Char_toNat (CL_Char_ofNatAux m) = m /\
   CL_Char_toNat (CL_Char_ofNatAux n) = n`
    by (conj_tac >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []) >>
  metis_tac []
QED

fun eval_closed_goal (g as (_, w)) =
  if null (free_vars w) then EVAL_TAC g else ALL_TAC g;

Theorem quot_pin_conditions_local:
  !dst k. CL_quotPredsOk (CL_Env_findQ dst) k ==>
    CL_litShapeOk (CL_quotPin k) /\ CL_ConstWF dst (CL_quotPin k) /\
    CL_IndWF (CL_quotPin k) /\ CL_CtorWF (CL_quotPin k) /\
    CL_RuleWF (CL_quotPin k)
Proof
  rpt gen_tac >> Cases_on `k` >>
  simp [quot_pin_cases_local, CL_quotPredsOk_def] >> strip_tac >>
  simp (quot_defs @ [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def,
                    CL_Expr_hasFvar_def, CL_Expr_allLevelParamsDefined_def,
                    CL_Level_allParamsDefined_def, CL_Expr_looseBVarsBounded_def,
                    CL_Expr_constsResolve_def, CL_IndWF_def, CL_CtorWF_def,
                    CL_RuleWF_def]) >>
  rpt conj_tac >> eval_closed_goal >> simp [quot_char_aux_11_local] >>
  TRY (first_assum ACCEPT_TAC)
QED

Theorem quot_pin_wf_local:
  !env k. CL_EnvWF env /\ CL_quotPredsOk (CL_Env_findQ env) k /\
    CL_Env_findQ env (CL_ConstantInfo_name (CL_quotPin k)) = NONE ==>
    CL_EnvWF <|consts := CL_quotPin k :: env.consts; tables := env.tables|>
Proof
  rpt gen_tac >> strip_tac >>
  `!n. IS_SOME (CL_Env_findQ env n) ==>
       IS_SOME (CL_Env_findQ
         <|consts := CL_quotPin k :: env.consts; tables := env.tables|> n)`
    by metis_tac [CL_Env_findQ_cons_of_isSome] >>
  `CL_quotPredsOk (CL_Env_findQ
     <|consts := CL_quotPin k :: env.consts; tables := env.tables|>) k`
    by (Cases_on `k` >> fs [CL_quotPredsOk_def]) >>
  drule quot_pin_conditions_local >> strip_tac >>
  irule CL_EnvWF_cons >> asm_simp_tac (srw_ss()) []
QED

(* Lean: ConLeche.Model.declQuotPB  Model_BasisQuot.lean:2850 *)
Theorem CL_Model_declQuotPB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (k:CL_QuotKind) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_quotPredsOk (CL_Env_findQ env) k ==>
       IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name (CL_quotPin k))) ==>
       CL_Model_CoverStep L env mp <| consts := (CL_quotPin k :: env.consts) ; tables := env.tables |>)
Proof
  rpt strip_tac >>
  `CL_EnvWF env /\ CL_Verify_BasisPinnedTT env (FST mp)`
    by fs [CL_Model_EnvModel_def] >>
  `CL_Env_findQ env (CL_ConstantInfo_name (CL_quotPin k)) = NONE`
    by (Cases_on `CL_Env_findQ env (CL_ConstantInfo_name (CL_quotPin k))` >> fs []) >>
  `CL_EnvWF <|consts := CL_quotPin k :: env.consts; tables := env.tables|>`
    by metis_tac [quot_pin_wf_local] >>
  Cases_on `k` >>
  gvs [CL_Model_CoverStep_def, quot_pin_cases_local, quot_first_names_local,
       CL_quotPredsOk_def] >|
  [metis_tac [CL_Model_extendQuot],
   metis_tac [CL_Model_quotStored_of, CL_Model_extendQuotMk],
   metis_tac [CL_Model_quotStored_of, CL_Model_quotMkStored_of,
              CL_Verify_BasisPinnedTT_eqStored, CL_Model_extendQuotLift],
   metis_tac [CL_Model_quotStored_of, CL_Model_quotMkStored_of, CL_Model_extendQuotInd],
   metis_tac [CL_Model_quotStored_of, CL_Model_quotMkStored_of,
              CL_Verify_BasisPinnedTT_eqStored, CL_Model_extendQuotSound]]
QED
