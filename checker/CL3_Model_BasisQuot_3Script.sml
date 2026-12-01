Theory CL3_Model_BasisQuot_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Quot CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Verify_Denote CLT_Kernel_Basis CLT_Kernel_ExprOps CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Model_BasisTypeOk_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Semantics_BasisType_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Prelude CLT_Verify_Denote_VClosed CLT_Semantics_WellDenoted
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quot_install_facts[local]:
  CL_ConstantInfo_name CL_quotA = CL_quotName /\
  CL_ConstantInfo_name CL_quotMkA = CL_quotMkName /\
  (CL_ConstantInfo_toConstantVal CL_quotA).levelParams = [CL_uN] /\
  (CL_ConstantInfo_toConstantVal CL_quotMkA).levelParams = [CL_uN] /\
  ~CL_natOpName CL_quotName /\ ~CL_natOpName CL_quotMkName /\
  CL_quotName <> CL_natName /\ CL_quotMkName <> CL_natName /\
  CL_quotName <> CL_natZeroName /\ CL_quotMkName <> CL_natZeroName /\
  CL_quotName <> CL_natSuccName /\ CL_quotMkName <> CL_natSuccName /\
  CL_eqName <> CL_quotName /\ CL_eqName <> CL_quotMkName /\
  CL_pinnedInfo CL_quotName = CL_quotA /\
  CL_pinnedInfo CL_quotMkName = CL_quotMkA /\
  (!psi. CL_Verify_pinnedStructT CL_quotName psi = SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])) /\
  (!psi. CL_Verify_pinnedStructT CL_quotMkName psi = SOME (CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN]))
Proof
  EVAL_TAC >> simp []
QED

val quot_head_tac =
  irule CL_Model_ConsHead_ofBasis >>
  simp [quot_install_facts, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def] >>
  fs [CL_quotA_def, CL_quotMkA_def];


(* Lean: ConLeche.Model.extendQuot  Model_BasisQuot.lean:217 *)
Theorem CL_Model_extendQuot:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_quotName = NONE ==>
       CL_EnvWF <| consts := (CL_quotA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_quotA :: env.consts) ; tables := env.tables |> ex))
Proof
  rpt strip_tac >>
  irule CL_Model_coverTo_cons >>
  rpt conj_tac >>
  TRY (qexists_tac `\psi. CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN]`) >>
  TRY (simp [quot_install_facts] >> simp [CL_quotA_def] >> NO_TAC) >>
  irule CL_Model_declStep_preserves_of_basis_cons >>
  simp [quot_install_facts, CL_Semantics_WellDenoted_def,
        CL_Model_denote_quotA_type, CL_Model_quotA_reading_eq,
        CL_Semantics_interp_def, CL_Model_WellDenotedTy_bconst_type,
        CL_Semantics_bval_mem_type] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (quot_head_tac >> NO_TAC) >> simp [CL_quotA_def]
QED

Theorem quot_mk_entry[local]:
  !CC. IS_SOME (CL_Model_ctorEntry CC CL_quotMkA) <=> CC = CL_quotName
Proof
  EVAL_TAC >> rw [] >> metis_tac []
QED

Theorem quot_mk_head[local]:
  !env ex q.
    CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
    !CC. IS_SOME (CL_Model_ctorEntry CC CL_quotMkA) ==>
      MEM CC ex \/
      ?cv caps. CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv caps) /\ caps.all = []
Proof
  rw [quot_mk_entry] >> DISJ2_TAC >>
  qexistsl_tac [`CL_ConstantVal_atLps (CL_ConstantInfo_toConstantVal CL_quotA) [q]`,
                `<| eta := F; all := []; nparams := 0; nIdx := 0;
                    ctors := []; neverZero := F |> : CL_IndCaps`] >>
  fs [CL_quotA_def, CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.extendQuotMk  Model_BasisQuot.lean:249 *)
Theorem CL_Model_extendQuotMk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       CL_Env_findQ env CL_quotMkName = NONE ==>
       CL_EnvWF <| consts := (CL_quotMkA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_quotMkA :: env.consts) ; tables := env.tables |> ex))
Proof
  rpt strip_tac >>
  `!psi. CL_Verify_denote
           (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_quotMkA)
              (\psi. CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN]))
           <| consts := CL_quotMkA :: env.consts; tables := env.tables |>
           psi 0 (CL_ConstantInfo_toConstantVal CL_quotMkA).type =
         SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_quotMk [psi CL_uN])`
    by metis_tac [CL_Model_denote_quotMkA_type, CL_Model_quotMkA_reading_eq] >>
  fs [quot_install_facts] >>
  irule CL_Model_coverTo_cons >>
  rpt conj_tac >>
  TRY (qexists_tac `\psi. CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN]`) >>
  TRY (simp [quot_install_facts] >> simp [CL_quotMkA_def] >> NO_TAC) >>
  TRY (rpt gen_tac >> disch_tac >>
       qpat_x_assum `CL_Env_findQ env CL_quotName = SOME _`
         (fn h => ACCEPT_TAC (MATCH_MP (Q.SPECL [`env`, `ex`, `q`] quot_mk_head) h)) >>
       NO_TAC) >>
  irule CL_Model_declStep_preserves_of_basis_cons >>
  simp [quot_install_facts, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_Model_WellDenotedTy_bconst_type,
        CL_Semantics_bval_mem_type] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (quot_head_tac >> NO_TAC) >> simp [CL_quotMkA_def]
QED
