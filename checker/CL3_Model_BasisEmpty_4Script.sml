Theory CL3_Model_BasisEmpty_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_Basis_Empty CLT_Verify_Denote_Pinned CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Verify_Denote CLT_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT3_Kernel_Env CLT_Kernel_Level CL3_Model_BasisStep_1 CL3_Model_BasisStep_2
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_Model_BasisTypeOk_1
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Semantics_BasisType_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_EnvPreds_1 CL3_Semantics_Decl_1 CL3_Model_BasisEmpty_1
  CL3_Model_BasisEmpty_2 CL3_Model_BasisEmpty_3
  CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem emptyRec_name_checks[local]:
  ~CL_natOpName (CL_ConstantInfo_name CL_emptyRecA) /\
  CL_ConstantInfo_name CL_emptyRecA <> CL_natName /\
  CL_ConstantInfo_name CL_emptyRecA <> CL_natZeroName /\
  CL_ConstantInfo_name CL_emptyRecA <> CL_natSuccName /\
  CL_eqName <> CL_ConstantInfo_name CL_emptyRecA /\
  CL_emptyRecA = CL_pinnedInfo (CL_ConstantInfo_name CL_emptyRecA)
Proof
  EVAL_TAC
QED

Theorem emptyRec_pin_read[local]:
  CL_Verify_pinnedStructT (CL_ConstantInfo_name CL_emptyRecA) psi =
  SOME (CL_Term_Term_const CL_Term_BConst_emptyRec [1; psi CL_uN])
Proof
  EVAL_TAC
QED

(* Lean: ConLeche.Model.extendEmptyRec  Model_BasisEmpty.lean:141 *)
Theorem CL_Model_extendEmptyRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_emptyName = SOME CL_emptyI ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_emptyRecA) = NONE ==>
       CL_EnvWF <| consts := (CL_emptyRecA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_emptyRecA :: env.consts) ; tables := env.tables |>
            ex))
Proof
  rpt strip_tac >>
  qabbrev_tac `AA = \psi. CL_Term_Term_const CL_Term_BConst_emptyRec [1; psi CL_uN]` >>
  `!psi. CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_emptyRecA) AA)
      <|consts := CL_emptyRecA :: env.consts; tables := env.tables|> psi 0
      (CL_ConstantInfo_toConstantVal CL_emptyRecA).type =
      SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [1; psi CL_uN])` by
    (gen_tac >> qspec_then `psi` (rewrite_tac o single o GSYM) CL_Model_emptyRecA_reading_eq >>
     qpat_assum `CL_SetTheory L` (fn hL =>
       qpat_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
         qpat_assum `CL_Env_findQ env CL_emptyName = SOME CL_emptyI` (fn he =>
           mp_tac (MATCH_MP (Q.SPECL [`AA`, `psi`]
             (MATCH_MP (Q.SPECL [`env`, `FST mp`]
               (MATCH_MP CL_Model_denote_emptyRecA_type hL)) hm)) he)))) >> simp []) >>
  `CL_Model_ConsHead env CL_emptyRecA AA` by
    (irule CL_Model_ConsHead_ofBasis >>
     simp [emptyRec_name_checks, emptyRec_pin_read, Abbr `AA`,
           CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def] >>
     fs [CL_emptyRecA_def]) >>
  irule CL_Model_coverTo_cons >> rpt conj_tac >> TRY (qexists_tac `AA`) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (simp [CL_emptyRecA_def] >> NO_TAC) >>
  irule CL_Model_declStep_preserves_of_basis_cons >>
  simp [emptyRec_name_checks, CL_Model_WellDenotedTy_bconst_type] >>
  rpt conj_tac >> rpt strip_tac >>
  gvs [CL_emptyRecA_def, CL_ConstantInfo_toConstantVal_def, Abbr `AA`,
       CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def, CL_Semantics_WellDenoted_def,
       CL_Semantics_interp_def, CL_Model_WellDenotedTy_bconst_type,
       CL_Semantics_bval_mem_type] >> metis_tac []
QED

Theorem empty_name_checks[local]:
  CL_ConstantInfo_name CL_emptyI = CL_emptyName /\
  CL_ConstantInfo_name CL_emptyRecA <> CL_emptyName
Proof
  EVAL_TAC
QED

Theorem empty_cons_wf[local]:
  CL_EnvWF env ==> CL_EnvWF <|consts := CL_emptyI :: env.consts; tables := env.tables|>
Proof
  strip_tac >> irule CL_EnvWF_cons >>
  simp [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def,
        CL_emptyI_def, CL_emptyA_def, CL_BasisDSL_type1_def, CL_BasisDSL_srt_def,
        CL_ConstantInfo_toConstantVal_def, CL_Expr_constsResolve_def] >>
  EVAL_TAC
QED

Theorem emptyRec_cons_wf[local]:
  CL_EnvWF env /\ CL_Env_findQ env CL_emptyName = SOME CL_emptyI ==>
  CL_EnvWF <|consts := CL_emptyRecA :: env.consts; tables := env.tables|>
Proof
  strip_tac >>
  `CL_Env_findQ <|consts := CL_emptyRecA :: env.consts; tables := env.tables|> CL_emptyName =
     SOME CL_emptyI` by (fs [CL_Env_findQ_def, FIND_thm, empty_name_checks]) >>
  irule CL_EnvWF_cons >>
  fs [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def, CL_emptyRecA_def,
        CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_pi_def, CL_BasisDSL_cnst_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_bv_def, CL_Expr_constsResolve_def] >>
  EVAL_TAC
QED

(* Lean: ConLeche.Model.declBasisPB_emptyK  Model_BasisEmpty.lean:185 *)
Theorem CL_Model_declBasisPB_emptyK:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Semantics_BasisInstallRun env (CL_BasisKind_installed CL_BasisKind_emptyK) env2 ==>
       CL_Model_CoverStep L env mp env2)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_BasisKind_installed_def, CL_Semantics_BasisInstallRun_def,
        empty_name_checks, IS_NONE_EQ_NONE] >>
  strip_tac >> gvs [] >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_EnvWF <|consts := CL_emptyI :: env.consts; tables := env.tables|>` by
    (irule empty_cons_wf >> simp []) >>
  `CL_Env_findQ <|consts := CL_emptyI :: env.consts; tables := env.tables|> CL_emptyName =
    SOME CL_emptyI` by simp [CL_Env_findQ_def, FIND_thm, empty_name_checks] >>
  `CL_EnvWF <|consts := CL_emptyRecA :: CL_emptyI :: env.consts; tables := env.tables|>` by
    (qspec_then `<|consts := CL_emptyI :: env.consts; tables := env.tables|>` mp_tac (GEN_ALL emptyRec_cons_wf) >> simp []) >>
  `CL_Model_CoverStep L env mp <|consts := CL_emptyI :: env.consts; tables := env.tables|>` by
    (irule CL_Model_extendEmpty >> simp []) >>
  fs [CL_Model_CoverStep_def] >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    irule (Q.SPECL [`[]`, `[]`, `[]`]
      (UNDISCH (Q.SPECL [`env`,
         `<|consts := CL_emptyI :: env.consts; tables := env.tables|>`,
         `<|consts := CL_emptyRecA :: CL_emptyI :: env.consts; tables := env.tables|>`, `mp`]
         (MATCH_MP CL_Model_CoverTo_trans hL))))) >>
  simp [] >> rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qspecl_then [`<|consts := CL_emptyI :: env.consts; tables := env.tables|>`, `mp1`] mp_tac
      (MATCH_MP CL_Model_extendEmptyRec hL)) >>
  simp [] >> disch_then (qspec_then `[]` ACCEPT_TAC)
QED
