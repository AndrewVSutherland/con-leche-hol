Theory CL3_Model_BasisBlocks_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CLT_Semantics_WellDenoted
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Model_Env_Laws CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Nat CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote CL3_Model_BasisStep_1 CL3_Model_BasisStep_2
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_Model_BasisTypeOk_1
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Semantics_BasisType_1 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3
  CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_BasisRules_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3
  CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5 CL3_Model_BasisBlocks_6 CL3_Model_BasisBlocks_7
  CL3_Model_BasisBlocks_8 CL3_Model_BasisBlocks_9 CL3_Model_BasisBlocks_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natRec_str_11[local]:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  `!n. n < 256 ==> CL_Char_toNat (CL_Char_ofNat n) = n` by
    (rw [CL_Char_ofNat_def] >>
     irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> decide_tac) >>
  `!a b. CL_Char_ofNat (ORD a) = CL_Char_ofNat (ORD b) <=> a = b` by
    (rpt gen_tac >> eq_tac >> simp [] >> disch_then (mp_tac o AP_TERM ``CL_Char_toNat``) >>
     asm_simp_tac (srw_ss()) [ORD_BOUND, ORD_11]) >>
  Induct >> Cases_on `t` >> fs [CL_Str_def]
QED

Theorem natRec_names[local]:
  let n = CL_ConstantInfo_name CL_natRecA in
    ~CL_natOpName n /\ n <> CL_natName /\ n <> CL_natZeroName /\
    n <> CL_natSuccName /\ CL_eqName <> n /\
    CL_pinnedInfo n = CL_natRecA /\
    (!psi. CL_Verify_pinnedStructT n psi =
       SOME (CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]))
Proof
  simp [LET_THM, CL_pinnedInfo_def, CL_Verify_pinnedStructT_def, CL_natOpName_def,
        CL_natOpNames_def, CL_natDivModNames_def,
        CL_natRecA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_eqName_def, CL_eqReflName_def, CL_natName_def,
        CL_natZeroName_def, CL_natSuccName_def,
        CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
        CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def, CL_natBleName_def,
        CL_natDivName_def, CL_natModName_def, CL_natGcdName_def,
        CL_natLandName_def, CL_natLorName_def, CL_natXorName_def,
        CL_natShiftLeftName_def, CL_natShiftRightName_def, natRec_str_11] >> EVAL_TAC
QED

Theorem natRec_ctorPins[local]:
  CL_pinnedInfo CL_natZeroName = CL_natZeroA /\
  CL_pinnedInfo CL_natSuccName = CL_natSuccA
Proof
  simp [CL_pinnedInfo_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def, natRec_str_11] >> EVAL_TAC
QED

Theorem natRec_consHead[local]:
  CL_EnvWF <| consts := CL_natRecA :: env.consts; tables := env.tables |> ==>
  CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
  CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
  CL_Model_ConsHead env CL_natRecA
    (\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])
Proof
  rpt strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  asm_simp_tac (srw_ss()) [SIMP_RULE (srw_ss()) [LET_THM] natRec_names,
                         CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def] >>
  rpt gen_tac >>
  disch_then (mp_tac o (fn th => TRANS th CL_Semantics_natRecA_eq)) >>
  simp [] >> rpt strip_tac >>
  gvs [CL_Semantics_natRecZeroRule_def, CL_Semantics_natRecSuccRule_def] >>
  simp [natRec_ctorPins] >> metis_tac [CL_natZeroA_def, CL_natSuccA_def]
QED

val natRecVal = `\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]`;
fun withModel th base args =
  DISCH_ALL (Q.SPECL args (UNDISCH (Q.SPECL [`env`,base]
    (UNDISCH (Q.ISPEC `(L:'V CL_SetTheory_ops)` th)))));
val natRecReading = REWRITE_RULE [CL_Model_natRecA_reading_eq] CL_Model_denote_natRecA_type;

fun closeGoal tac g = let val r = tac g in if null (#1 r) then r else NO_TAC g end;

(* Lean: ConLeche.Model.extendNatRec  Model_BasisBlocks.lean:1382 *)
Theorem CL_Model_extendNatRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_natName = SOME CL_natI ==>
       CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
       CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_natRecA) = NONE ==>
       CL_EnvWF <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> ex))
Proof
  rpt strip_tac >>
  `!psi. CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_natRecA)
           (\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]))
           <| consts := CL_natRecA :: env.consts; tables := env.tables |> psi 0
           (CL_ConstantInfo_toConstantVal CL_natRecA).type =
         SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_natRec [psi CL_uN])` by
    (gen_tac >> irule (withModel natRecReading `FST mp` [natRecVal,`psi`]) >>
     asm_simp_tac (srw_ss()) [] >> qexists_tac `L` >> asm_simp_tac (srw_ss()) []) >>
  irule (BETA_RULE (withModel CL_Model_coverTo_cons `mp` [`CL_natRecA`,natRecVal,`ex`])) >>
  asm_simp_tac (srw_ss()) [] >> rpt conj_tac >>
  TRY (closeGoal (simp [CL_natRecA_def])) >>
  irule (BETA_RULE (withModel CL_Model_declStep_preserves_of_basis_rec_cons `mp`
    [`CL_natRecA`,natRecVal])) >>
  asm_simp_tac (srw_ss()) [SIMP_RULE (srw_ss()) [LET_THM] natRec_names,
                         CL_Semantics_WellDenoted_def, natRec_consHead,
                         CL_Model_WellDenotedTy_bconst_type,
                         CL_Semantics_interp_def, CL_Semantics_bval_mem_type] >>
  rpt conj_tac >>
  TRY (closeGoal (simp [CL_natRecA_def, CL_ConstantInfo_toConstantVal_def,
                       CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def])) >>
  rpt strip_tac >>
  irule (BETA_RULE (withModel CL_Model_recRules_cons_rec `mp`
    [`CL_natRecA`,natRecVal,`CL_ConstantInfo_toConstantVal CL_natRecA`,`3`,`3`,`F`,
     `[CL_Semantics_natRecZeroRule; CL_Semantics_natRecSuccRule]`])) >>
  asm_simp_tac (srw_ss()) [] >> rpt conj_tac >>
  TRY (closeGoal (ACCEPT_TAC CL_Semantics_natRecA_eq ORELSE ACCEPT_TAC (SYM CL_Semantics_natRecA_eq))) >>
  rpt strip_tac >> gvs [] >>
  metis_tac [CL_Model_natRecZeroLaw, CL_Model_natRecSuccLaw]
QED
