Theory CL3_Model_BasisAtBlock_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_EvalLemmas CLT_Prelude CLT3_Kernel_Basis_Quot CLT3_Kernel_Basis CLT3_Kernel_Level CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Basis
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_Basis_Names CLT3_Kernel_Canon CLT_Kernel_Level CLT_SetTheory_Core CLT_Verify_Denote_Pinned
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4 CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
  CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
  CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22
  CL3_Model_BasisQuot_23 CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25 CL3_Model_BasisQuot_26
  CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Semantics_Decl_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisAtBlock_1
  CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5
  CL3_Model_BasisAtBlock_6 CL3_Model_BasisAtBlock_7 CL3_Model_BasisAtBlock_8 CL3_Model_BasisAtBlock_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotPin_cases_local:
  CL_quotPin CL_QuotKind_type = CL_quotA /\
  CL_quotPin CL_QuotKind_ctor = CL_quotMkA /\
  CL_quotPin CL_QuotKind_lift = CL_quotLiftA /\
  CL_quotPin CL_QuotKind_ind = CL_quotIndA /\
  CL_quotPin CL_QuotKind_sound = CL_quotSoundA
Proof
  simp [CL_quotPin_def, CL_BasisKind_decls_def, CL_quotBasis_def,
        CL_QuotKind_slot_def, CL_List_getD_def, CL_Option_getD_def,
        numeralTheory.numeral_suc, oEL_def]
QED

val quot_defs = [CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def,
                 CL_quotIndA_def, CL_quotSoundA_def];

Theorem quotPin_reserved_local:
  !k. MEM (CL_ConstantInfo_name (CL_quotPin k)) CL_reservedBasisNames /\
      CL_pinnedInfo (CL_ConstantInfo_name (CL_quotPin k)) = CL_quotPin k
Proof
  Cases >> simp (quot_defs @ [quotPin_cases_local, CL_reservedBasisNames_def,
     CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def, CL_pinnedInfo_def,
     CL_eqName_def, CL_eqReflName_def, CL_natName_def, CL_natZeroName_def,
     CL_natSuccName_def, CL_emptyName_def, CL_falseName_def, CL_quotName_def,
     CL_quotMkName_def, CL_quotLiftName_def, CL_quotIndName_def, CL_quotSoundName_def,
     CL_Str_11])
QED

Theorem quotAt_no_plain_local:
  !k cv cv2 mI rP isK rules.
    CL_quotAt k cv = CL_ConstantInfo_recInfo cv2 mI rP isK rules ==>
    !r. MEM r rules ==> r.fire <> CL_RecRuleFire_plain
Proof
  Cases >> simp (quot_defs @ [CL_quotAt_def, quotPin_cases_local,
     CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def,
     CL_BasisDSL_ruleAt_def, CL_RecRuleFire_atLps_def]) >>
  rpt strip_tac >> gvs []
QED

Theorem quotPin_ind_local:
  !k cv caps. CL_quotPin k = CL_ConstantInfo_indInfo cv caps ==> CL_quotPin k = CL_quotA
Proof
  Cases >> simp (quotPin_cases_local :: quot_defs)
QED

Theorem quotPin_ctor_local:
  !k cv a b iT E.
    CL_quotPin k = CL_ConstantInfo_ctorInfo cv a b iT ==>
    CL_quotPredsOk (CL_Env_findQ E) k ==>
    CL_quotPin k = CL_quotMkA /\ IS_SOME (CL_Env_findQ E CL_quotName)
Proof
  Cases >> simp (quotPin_cases_local :: CL_quotPredsOk_def :: quot_defs)
QED

val have_assms = rpt conj_tac >> first_assum ACCEPT_TAC;

fun with_set_theory th k =
  qpat_assum ‘CL_SetTheory L’ (fn h => k (MP (ISPEC (rand (concl h)) th) h));

(* Lean: ConLeche.Model.declQuotPB_at  Model_BasisAtBlock.lean:1170 *)
Theorem CL_Model_declQuotPB_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L E (FST mp) /\ CL_Model_EnvModelM L E (FST mp) (SND mp) ==>
       (!(k:CL_QuotKind) (cv:CL_ConstantVal).
          CL_Semantics_DeclQuotRun E k cv env2 ==> CL_EnvWF env2 ==> CL_Model_CoverStep L E mp env2))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Semantics_DeclQuotRun_def] >>
  disch_then strip_assume_tac >> disch_tac >>
  ‘CL_ConstantInfo_name (CL_quotAt k cv) = CL_ConstantInfo_name (CL_quotPin k)’ by
    simp [CL_quotAt_def, CL_Verify_atLps_name] >>
  ‘(CL_ConstantInfo_toConstantVal (CL_quotAt k cv)).levelParams = cv.levelParams’ by
    simp [CL_quotAt_def, CL_Verify_atLps_cv, CL_ConstantVal_atLps_def] >>
  ‘CL_Env_findQ E (CL_ConstantInfo_name (CL_quotPin k)) = NONE’ by fs [IS_NONE_EQ_NONE] >>
  ‘CL_Verify_PinCopy (CL_quotAt k cv) (CL_quotPin k)’ by
    (fs [CL_Verify_PinCopy_def, CL_quotPinHit_def] >>
     simp [Once CL_quotAt_def, CL_nodup_of_nameNodup]) >>
  qspecl_then [‘k’] strip_assume_tac quotPin_reserved_local >>
  ‘CL_Verify_PinCopy (CL_quotPin k) (CL_pinnedInfo (CL_ConstantInfo_name (CL_quotPin k)))’ by
    metis_tac [CL_Model_pinCopy_self] >>
  qabbrev_tac ‘env1 = <| consts := CL_quotPin k :: E.consts; tables := E.tables |>’ >>
  ‘CL_Model_RenRel F [CL_quotPin k] E env1 env2’ by
    (simp [Abbr ‘env1’, ASSUME ``env2 = <| consts := CL_quotAt k cv :: E.consts; tables := E.tables |>``] >>
     irule CL_Model_RenRel_cons >> simp [CL_Model_RenRel_refl]) >>
  with_set_theory CL_Model_declQuotPB (qspecl_then [‘E’, ‘k’, ‘mp’] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  impl_tac >- simp [IS_NONE_EQ_NONE] >>
  simp [GSYM (ASSUME ``Abbrev (env1 = <| consts := CL_quotPin k :: E.consts; tables := E.tables |>)`` |> REWRITE_RULE [markerTheory.Abbrev_def]),
        CL_Model_CoverStep_def, CL_Model_CoverTo_def] >>
  disch_then (qx_choose_then ‘mp1’ strip_assume_tac) >>
  with_set_theory CL_Model_coverStep_head
    (qspecl_then [‘E’, ‘env1’, ‘env2’, ‘CL_quotPin k’, ‘CL_quotAt k cv’, ‘[CL_quotPin k]’, ‘mp’] mp_tac) >>
  impl_tac >- simp [] >> disch_then (qspec_then ‘mp1’ mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  impl_tac >- simp [Abbr ‘env1’] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  impl_tac >- simp [Once CL_quotAt_def] >> impl_tac >- simp [] >>
  impl_tac >- metis_tac [quotAt_no_plain_local] >>
  impl_tac >- metis_tac [quotPin_ind_local] >>
  impl_tac >-
    (rpt strip_tac >>
     drule_all quotPin_ctor_local >> strip_tac >> simp [] >>
     with_set_theory CL_Model_quotStored_of (qspecl_then [‘E’, ‘mp’] mp_tac) >> simp []) >>
  disch_then (qx_choose_then ‘mp2’ strip_assume_tac) >>
  qpat_assum ‘env2 = _’ (fn h => ONCE_REWRITE_TAC [GSYM h]) >>
  rewrite_tac [CL_Model_CoverStep_def, CL_Model_CoverTo_def] >> qexists_tac ‘mp2’ >>
  conj_tac >- have_assms >> conj_tac >-
    (with_set_theory CL_Model_CoverRel_ren
       (qspecl_then [‘F’, ‘[CL_quotPin k]’, ‘E’, ‘env1’, ‘env2’, ‘mp’] mp_tac) >>
     impl_tac >- have_assms >> disch_then (qspec_then ‘mp1’ mp_tac) >>
     impl_tac >- have_assms >> disch_then (qspec_then ‘mp2’ mp_tac) >>
     impl_tac >- have_assms >> impl_tac >- have_assms >>
     impl_tac >- have_assms >> impl_tac >- have_assms >> disch_then ACCEPT_TAC) >>
  metis_tac []
QED
