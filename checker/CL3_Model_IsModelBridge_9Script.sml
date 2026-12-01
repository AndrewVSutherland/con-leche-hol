Theory CL3_Model_IsModelBridge_9
Ancestors
  CL_EvalLemmas CLT3_Kernel_Basis_Quot CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Basis
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_Basis_Names CLT_Verify_Denote_Pinned CLT_Kernel_Level CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3
  CL3_Kernel_Inductives_IotaRead_1 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2
  CL3_Model_IsModelBridge_3 CL3_Model_IsModelBridge_4 CL3_Model_IsModelBridge_5 CL3_Model_IsModelBridge_6
  CL3_Model_IsModelBridge_7 CL3_Model_IsModelBridge_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_quot_pin_copy:
  CL_Model_EnvModel L env acval /\
  CL_Env_findQ env n = SOME ci /\ MEM n CL_reservedBasisNames ==>
  CL_Verify_PinCopy ci (CL_pinnedInfo n)
Proof
  simp [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_def] >>
  metis_tac []
QED

Theorem bridge_quot_pins:
  (CL_pinnedInfo CL_quotMkName = CL_quotMkA) /\
  (CL_pinnedInfo CL_quotLiftName = CL_quotLiftA) /\
  (CL_pinnedInfo CL_quotIndName = CL_quotIndA)
Proof
  simp [CL_pinnedInfo_def, CL_quotMkName_def, CL_quotLiftName_def,
        CL_quotIndName_def, CL_quotName_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
        CL_emptyName_def, CL_falseName_def, CL_Str_11]
QED

Theorem bridge_quot_reserved:
  MEM CL_quotMkName CL_reservedBasisNames /\
  MEM CL_quotLiftName CL_reservedBasisNames /\
  MEM CL_quotIndName CL_reservedBasisNames
Proof
  simp [CL_reservedBasisNames_def]
QED

Theorem bridge_quot_mk_stored:
  CL_Model_EnvModel L env acval /\
  CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  oEL i rules = SOME rl /\ rl.ctor = CL_quotMkName ==>
  ?c. CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [c])
Proof
  rpt strip_tac >>
  `MEM rl rules` by (fs [oEL_EQ_EL, MEM_EL] >> metis_tac []) >>
  `?cvj cnP cnF TT. CL_Env_findQ env CL_quotMkName =
    SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` by
    (fs [CL_Model_EnvModel_def, CL_RecCtorsStored_def] >> metis_tac []) >>
  `CL_Verify_PinCopy (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) CL_quotMkA` by
    (simp [GSYM (CONJUNCT1 bridge_quot_pins)] >>
     irule bridge_quot_pin_copy >> simp [CL_reservedBasisNames_def] >>
     metis_tac []) >>
  fs [CL_Verify_PinCopy_def, CL_ConstantInfo_toConstantVal_def] >>
  `LENGTH cvj.levelParams = 1` by
    fs [CL_quotMkA_def, CL_ConstantInfo_toConstantVal_def] >>
  fs [LENGTH_EQ_1] >> metis_tac []
QED

Theorem bridge_quot_at_cases:
  (!cv. CL_quotAt CL_QuotKind_type cv = CL_ConstantInfo_atLps CL_quotA cv.levelParams) /\
  (!cv. CL_quotAt CL_QuotKind_ctor cv = CL_ConstantInfo_atLps CL_quotMkA cv.levelParams) /\
  (!cv. CL_quotAt CL_QuotKind_lift cv = CL_ConstantInfo_atLps CL_quotLiftA cv.levelParams) /\
  (!cv. CL_quotAt CL_QuotKind_ind cv = CL_ConstantInfo_atLps CL_quotIndA cv.levelParams) /\
  (!cv. CL_quotAt CL_QuotKind_sound cv = CL_ConstantInfo_atLps CL_quotSoundA cv.levelParams)
Proof
  simp [CL_quotAt_def, CL_quotPin_def, CL_BasisKind_decls_def, CL_quotBasis_def,
        CL_QuotKind_slot_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem bridge_quot_rec_at:
  (!cv mI rP isK rules ps i rl.
    CL_ConstantInfo_recInfo cv mI rP isK rules = CL_ConstantInfo_atLps CL_quotLiftA ps /\
    oEL i rules = SOME rl ==>
    cv.name = CL_quotLiftName /\ cv.levelParams = ps /\ i = 0 /\ rules = [rl] /\
    rl.ctor = CL_quotMkName) /\
  (!cv mI rP isK rules ps i rl.
    CL_ConstantInfo_recInfo cv mI rP isK rules = CL_ConstantInfo_atLps CL_quotIndA ps /\
    oEL i rules = SOME rl ==>
    cv.name = CL_quotIndName /\ cv.levelParams = ps /\ i = 0 /\ rules = [rl] /\
    rl.ctor = CL_quotMkName)
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  gvs [CL_quotLiftA_def, CL_quotIndA_def, CL_ConstantInfo_atLps_def,
       CL_ConstantInfo_toConstantVal_def, CL_ConstantVal_atLps_def,
       CL_BasisDSL_ruleAt_def, oEL_def, AllCaseEqs()]
QED

Theorem bridge_quot_pin_lengths:
  (CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules) CL_quotLiftA ==>
   LENGTH cv.levelParams = 2) /\
  (CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules) CL_quotIndA ==>
   LENGTH cv.levelParams = 1)
Proof
  simp [CL_Verify_PinCopy_def, CL_ConstantInfo_toConstantVal_def,
        CL_quotLiftA_def, CL_quotIndA_def]
QED

(* Lean: ConLeche.quot_reads  Model_IsModelBridge.lean:581 *)
Theorem CL_quot_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          (!(k:CL_QuotKind) (cvq:CL_ConstantVal).
             CL_ConstantInfo_recInfo cv mI rP isK rules = CL_quotAt k cvq ==>
             (!(i:num) (rl:CL_RecRule).
                oEL i rules = SOME rl ==> CL_ruleReadsB (CL_Env_findQ env) cv mI rP i rl))))
Proof
  rpt strip_tac >> Cases_on `k` >> RULE_ASSUM_TAC (REWRITE_RULE [bridge_quot_at_cases]) >>
  TRY (fs [CL_quotA_def, CL_quotMkA_def, CL_quotSoundA_def,
                  CL_ConstantInfo_atLps_def] >> NO_TAC)
  >- (drule_all (CONJUNCT1 bridge_quot_rec_at) >> strip_tac >>
      `LENGTH cv.levelParams = 2` by
        (`CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules)
            (CL_pinnedInfo cv.name)` by
           metis_tac [bridge_quot_pin_copy, bridge_quot_reserved] >>
         qpat_x_assum `cv.name = CL_quotLiftName` (fn hn =>
           qpat_x_assum `CL_Verify_PinCopy _ (CL_pinnedInfo _)`
             (mp_tac o REWRITE_RULE [hn, bridge_quot_pins])) >>
         metis_tac [CONJUNCT1 bridge_quot_pin_lengths]) >>
      `?c. CL_Env_findQ env CL_quotMkName =
        SOME (CL_ConstantInfo_atLps CL_quotMkA [c])` by
        metis_tac [bridge_quot_mk_stored] >>
      `?a b. cvq.levelParams = [a;b]` by metis_tac [LENGTH2] >>
      qpat_x_assum `CL_ConstantInfo_recInfo _ _ _ _ _ = CL_ConstantInfo_atLps _ _`
        (fn th =>
          qpat_x_assum `cvq.levelParams = [a;b]` (fn lps =>
            mp_tac (REWRITE_RULE [GSYM (REWRITE_RULE [lps] th)]
                      (Q.SPECL [`a`,`b`,`c`,`CL_Env_findQ env`] CL_quotLift_reads)))) >>
      gvs [])
  >- (drule_all (CONJUNCT2 bridge_quot_rec_at) >> strip_tac >>
      `LENGTH cv.levelParams = 1` by
        (`CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules)
            (CL_pinnedInfo cv.name)` by
           metis_tac [bridge_quot_pin_copy, bridge_quot_reserved] >>
         qpat_x_assum `cv.name = CL_quotIndName` (fn hn =>
           qpat_x_assum `CL_Verify_PinCopy _ (CL_pinnedInfo _)`
             (mp_tac o REWRITE_RULE [hn, bridge_quot_pins])) >>
         metis_tac [CONJUNCT2 bridge_quot_pin_lengths]) >>
      `?c. CL_Env_findQ env CL_quotMkName =
        SOME (CL_ConstantInfo_atLps CL_quotMkA [c])` by
        metis_tac [bridge_quot_mk_stored] >>
      `?a. cvq.levelParams = [a]` by metis_tac [LENGTH_EQ_1] >>
      qpat_x_assum `CL_ConstantInfo_recInfo _ _ _ _ _ = CL_ConstantInfo_atLps _ _`
        (fn th =>
          qpat_x_assum `cvq.levelParams = [a]` (fn lps =>
            mp_tac (REWRITE_RULE [GSYM (REWRITE_RULE [lps] th)]
                      (Q.SPECL [`a`,`c`,`CL_Env_findQ env`] CL_quotInd_reads)))) >>
      gvs [])
QED
