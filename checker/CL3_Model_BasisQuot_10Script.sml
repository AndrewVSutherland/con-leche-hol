Theory CL3_Model_BasisQuot_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_EvalLemmas CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CLT_Semantics_WellDenoted
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Verify_Denote_Pinned CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote CL3_Model_BasisStep_1 CL3_Model_BasisStep_2
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_Model_BasisTypeOk_1
  CL3_Semantics_BasisRules_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Semantics_BasisType_1 CL3_Model_RecRulesCons_1
  CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotInd_head_data[local]:
  CL_ConstantInfo_name CL_quotIndA = CL_quotIndName /\
  (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams = [CL_uN] /\
  (!cv caps. CL_quotIndA <> CL_ConstantInfo_indInfo cv caps) /\
  (!cv np nf it. CL_quotIndA <> CL_ConstantInfo_ctorInfo cv np nf it) /\
  (!cv t h. CL_quotIndA <> CL_ConstantInfo_defnInfo cv t h) /\
  (!cv. CL_quotIndA <> CL_ConstantInfo_axiomInfo cv)
Proof
  simp [CL_quotIndA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

val quot_names = [CL_eqName_def, CL_eqReflName_def, CL_natName_def,
                  CL_natZeroName_def, CL_natSuccName_def, CL_emptyName_def,
                  CL_falseName_def, CL_quotName_def, CL_quotMkName_def,
                  CL_quotIndName_def, CL_quotLiftName_def, CL_Str_11];

Theorem quotInd_head[local]:
  !env x.
    CL_EnvWF <|consts := CL_quotIndA :: env.consts; tables := env.tables|> ==>
    CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
    CL_Model_ConsHead env CL_quotIndA
      (\psi. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN])
Proof
  rpt strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  simp (quot_names @ [quotInd_head_data, CL_pinnedInfo_def, CL_Verify_pinnedStructT_def,
                      CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def]) >>
  ONCE_REWRITE_TAC [CL_Semantics_quotIndA_eq] >>
  simp [CL_Semantics_quotIndRule_def] >>
  qpat_x_assum `CL_Env_findQ env _ = SOME _` mp_tac >>
  simp (quot_names @ [CL_ConstantInfo_atLps_def, CL_quotMkA_def])
QED

(* Lean: ConLeche.Model.extendQuotInd  Model_BasisQuot.lean:1248 *)
Theorem CL_Model_extendQuotInd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_quotIndA) = NONE ==>
       CL_EnvWF <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> ex))
Proof
  rpt strip_tac >>
  (fn g as (asl,_) =>
    let
      fun hyp name = ASSUME (List.find (fn t =>
        let val h = #1 (strip_comb t) in is_const h andalso #Name (dest_thy_const h) = name end) asl |> valOf)
      val hL = hyp "CL_SetTheory"
      val hm = hyp "CL_Model_EnvModel"
      val hmm = hyp "CL_Model_EnvModelM"
      val A = `(\psi:CL_Name -> num. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN])`
      fun solve ts = EVERY ts >> NO_TAC
      fun model th = MATCH_MP (Q.SPECL [`env`, `mp`] (MATCH_MP (Q.SPEC `L` th) hL)) (CONJ hm hmm)
      val cover = Q.SPECL [`CL_quotIndA`, A, `ex`] (model CL_Model_coverTo_cons)
      val step = Q.SPECL [`CL_quotIndA`, A] (model CL_Model_declStep_preserves_of_basis_rec_cons)
      val rules = Q.SPECL [`CL_quotIndA`, A, `(CL_ConstantInfo_toConstantVal CL_quotIndA)`,
                           `4`, `4`, `F`, `[CL_Semantics_quotIndRule]`]
                          (model CL_Model_recRules_cons_rec)
      val den = Q.SPECL [A, `q`, `x`] (MATCH_MP
                 (Q.SPECL [`env`, `FST mp`] (MATCH_MP (Q.SPEC `L` CL_Model_denote_quotIndA_type) hL)) hm)
      fun lookup name = ASSUME (valOf (List.find (fn t => is_eq t andalso
        let val xs = #2 (strip_comb (lhs t)) in
          length xs = 2 andalso is_const (List.last xs) andalso
          #Name (dest_thy_const (List.last xs)) = name
        end) asl))
      val psi = mk_var ("psi", ``:CL_Name -> num``)
      val hty = GEN psi (MP (MP (SPEC psi den) (lookup "CL_quotName")) (lookup "CL_quotMkName"))
      val head = MP (MP (Q.SPECL [`env`, `x`] quotInd_head) (hyp "CL_EnvWF")) (lookup "CL_quotMkName")
    in
      (assume_tac hty >> assume_tac head >>
      irule cover >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (solve [simp [quotInd_head_data]]) >>
      irule step >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (solve [simp (quot_names @ [quotInd_head_data, CL_natOpName_def, CL_natOpNames_def,
                    CL_natDivModNames_def, CL_natPredName_def, CL_natAddName_def,
                    CL_natSubName_def, CL_natMulName_def, CL_natPowName_def,
                    CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def, CL_natModName_def,
                    CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def, CL_natXorName_def,
                    CL_natShiftLeftName_def, CL_natShiftRightName_def,
                    CL_Semantics_WellDenoted_def])]) >>
      TRY (solve [rpt strip_tac >> fs [quotInd_head_data]]) >>
      TRY (solve [simp []]) >>
      TRY (solve [simp [CL_Model_quotIndA_reading_eq, CL_Model_WellDenotedTy_bconst_type]]) >>
      TRY (solve [simp [CL_Model_quotIndA_reading_eq, CL_Semantics_interp_def, CL_Semantics_bval_mem_type]]) >>
      rpt strip_tac >> irule rules >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (ACCEPT_TAC CL_Semantics_quotIndA_eq) >>
      simp [] >> metis_tac [CL_Model_quotIndLaw]
      ) g
    end)
QED
