Theory CL3_Model_BasisFalse_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Semantics_Interp
  CLT3_Kernel_Inductives_StructParts CLT_Verify_Denote_Pinned CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Derive_Sigma CL_Verify_Denote_1 CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_Basis_False
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_Verify_EnvWF CLT_Model_Currency
  CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_PropWhen_1 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Model_BasisTypeOk_1 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4
  CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9
  CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12 CL3_Model_BasisLfp_13 CL3_Model_BasisLfp_14
  CL3_Model_BasisLfp_15 CL3_Model_BasisLfp_16 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Semantics_BasisType_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_BasisFalse_1
  CLT_Prelude CLT_Kernel_Basis_Builder CLT_SetModel_Value CLT_Verify_Denote_VClosed
  CL_Semantics_WellDenoted_1 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem false_install_name[local]:
  CL_ConstantInfo_name CL_falseI = CL_falseName
Proof
  simp [CL_falseI_def, CL_falseA_def, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

Theorem false_install_pinned[local]:
  CL_pinnedInfo CL_falseName = CL_falseI /\
  (!psi. CL_Verify_pinnedStructT CL_falseName psi =
          SOME (CL_Term_Term_const CL_Term_BConst_empty [0])) /\
  ~CL_natOpName CL_falseName /\
  CL_falseName <> CL_natName /\ CL_falseName <> CL_natZeroName /\
  CL_falseName <> CL_natSuccName /\ CL_eqName <> CL_falseName
Proof
  simp [CL_pinnedInfo_def, CL_Verify_pinnedStructT_def,
        CL_natOpName_def, CL_natOpNames_def, CL_natDivModNames_def,
        CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
        CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
        CL_natBleName_def, CL_natDivName_def, CL_natModName_def,
        CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
        CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def,
        CL_falseName_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
        CL_emptyName_def, CL_Str_11]
QED

fun false_model_premises ttac =
  qpat_assum `CL_SetTheory L` (fn set =>
    qpat_assum `CL_Model_EnvModel L env (FST mp)` (fn model =>
      qpat_assum `CL_Model_EnvModelM L env (FST mp) (SND mp)` (fn modelM =>
        ttac set (CONJ model modelM))));

Theorem false_install_preserves[local]:
  !(L:'V CL_SetTheory_ops) env mp.
  CL_SetTheory L /\ CL_Model_EnvModel L env (FST mp) /\
  CL_Model_EnvModelM L env (FST mp) (SND mp) /\
  CL_Env_findQ env CL_falseName = NONE /\
  CL_EnvWF <|consts := CL_falseI :: env.consts; tables := env.tables|> ==>
  ?mp'.
    (CL_Model_EnvModel L <|consts := CL_falseI :: env.consts; tables := env.tables|> (FST mp') /\
     CL_Model_EnvModelM L <|consts := CL_falseI :: env.consts; tables := env.tables|> (FST mp') (SND mp')) /\
    FST mp' = CL_Verify_acvalWith (FST mp) CL_falseName
      (\psi. CL_Term_Term_const CL_Term_BConst_empty [0])
Proof
  rpt gen_tac >> strip_tac >>
  `CL_Model_ConsHead env CL_falseI (\psi. CL_Term_Term_const CL_Term_BConst_empty [0])` by
    (irule CL_Model_ConsHead_ofBasis >>
     simp [false_install_name, false_install_pinned, CL_Term_Term_Closed_def,
           CL_Term_Term_bvarsBelow_def] >> simp [CL_falseI_def]) >>
  false_model_premises (fn th => fn hm =>
    mp_tac (REWRITE_RULE [false_install_name] (Q.SPECL [`CL_falseI`,
      `\psi. CL_Term_Term_const CL_Term_BConst_empty [0]`]
      (MATCH_MP (Q.SPECL [`env`, `mp`]
        (MATCH_MP CL_Model_declStep_preserves_of_basis_cons th)) hm))) >>
    simp [false_install_pinned, CL_Model_denote_falseA_type, CL_Semantics_interp_def,
          MATCH_MP CL_Semantics_WellDenoted_const th,
          MATCH_MP CL_Model_WellDenotedTy_bconst_type th,
          MATCH_MP CL_Semantics_bval_mem_type th] >>
    simp [CL_falseI_def])
QED

Theorem false_install_data[local]:
  (CL_Model_emptyLfp L CL_falseName 0).names = [CL_falseName] /\
  (CL_Model_emptyLfp L CL_falseName 0).k = 1 /\
  (CL_Model_emptyLfp L CL_falseName 0).N = 1 /\
  CL_Model_LfpDatum_member (CL_Model_emptyLfp L CL_falseName 0) 0 = CL_falseName /\
  (CL_Model_emptyLfp L CL_falseName 0).nctors 0 = 0 /\
  (!psi. (CL_Model_emptyLfp L CL_falseName 0).params psi = [])
Proof
  simp [CL_Model_emptyLfp_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

Theorem false_install_not_ctor[local]:
  !cv nPc nF iT. CL_falseI <> CL_ConstantInfo_ctorInfo cv nPc nF iT
Proof
  simp [CL_falseI_def]
QED

Theorem false_install_find[local]:
  CL_Env_findQ <|consts := CL_falseI :: env.consts; tables := env.tables|> CL_falseName =
  SOME CL_falseI
Proof
  simp [CL_Env_findQ_cons, false_install_name]
QED

val false_cv = `CL_ConstantInfo_toConstantVal CL_falseA`;
val false_caps = `<|eta := F; all := [CL_falseName]; nparams := 0; nIdx := 0;
                    ctors := []; neverZero := F|> : CL_IndCaps`;
val false_env = `<|consts := CL_falseI :: env.consts; tables := env.tables|>`;
val false_A = `\psi. CL_Term_Term_const CL_Term_BConst_empty [0]`;
val false_val = `CL_Verify_acvalWith (FST mp) CL_falseName
                   (\psi. CL_Term_Term_const CL_Term_BConst_empty [0])`;
val false_cv_simps = [CL_falseA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_prop_def];

(* Lean: ConLeche.Model.extendFalse  Model_BasisFalse.lean:55 *)
Theorem CL_Model_extendFalse:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_falseName = NONE ==>
       CL_EnvWF <| consts := (CL_falseI :: env.consts) ; tables := env.tables |> ==>
       CL_Model_CoverStep L env mp <| consts := (CL_falseI :: env.consts) ; tables := env.tables |>)
Proof
  rpt strip_tac >>
  rw [CL_Model_CoverStep_def] >>
  irule CL_Model_coverTo_addLfp >>
  simp [] >>
  qexistsl_tac [`CL_Model_emptyLfp L CL_falseName 0`,
    `CL_Verify_acvalWith (FST mp) CL_falseName (\psi. CL_Term_Term_const CL_Term_BConst_empty [0])`,
    `[CL_falseName]`] >>
  simp [false_install_data] >> rpt conj_tac
  >| [
    (`?mp'.
        (CL_Model_EnvModel L <|consts := CL_falseI :: env.consts; tables := env.tables|> (FST mp') /\
         CL_Model_EnvModelM L <|consts := CL_falseI :: env.consts; tables := env.tables|> (FST mp') (SND mp')) /\
        FST mp' = CL_Verify_acvalWith (FST mp) CL_falseName
          (\psi. CL_Term_Term_const CL_Term_BConst_empty [0])` by
       (mp_tac (Q.SPECL [`L`, `env`, `mp`] false_install_preserves) >> simp []) >>
     false_model_premises (fn th => fn hm =>
       mp_tac (REWRITE_RULE [false_install_name]
         (Q.SPECL [`CL_falseI`, false_A, `[]`]
           (MATCH_MP (Q.SPECL [`env`, `mp`]
             (MATCH_MP CL_Model_coverA_pend th)) hm)))) >>
     simp [false_install_not_ctor] >>
     disch_then match_mp_tac >> qexists_tac `mp'` >> simp []),
    (simp [false_install_data, false_install_find, CL_falseI_def]),
    (irule (Q.SPECL [`env`, `CL_falseI`, false_cv, false_caps] CL_Model_lfpOwn_former0) >>
     simp ([false_install_data, false_install_name, CL_falseI_def] @ false_cv_simps)),
    (rw [CL_Model_emptyLfp_def] >>
     irule (Q.SPECL [false_env, false_cv, false_caps]
              (UNDISCH (Q.SPEC `L` CL_Model_lfp0_caps))) >>
     simp ([false_install_find, CL_falseI_def, CL_formerZ_def, CL_formerResSort_def,
            CL_Expr_piResult_def, CL_Level_zeronessOf_def, CL_PropWhen_holds_ifAllZero] @
           false_cv_simps)),
    (irule CL_Model_emptyLfp_clause >>
     simp [CL_Verify_acvalWith_def, CL_Semantics_interp_def, CL_SetModel_bval_def]),
    (mp_tac (Q.SPECL [`env`, false_cv, false_caps]
               (UNDISCH (Q.SPEC `L` CL_Model_lfp0_stored))) >>
     simp ([CL_falseI_def, CL_Model_emptyLfp_def] @ false_cv_simps)),
    (rw [CL_Model_emptyLfp_def] >> irule CL_Model_lfp0_ctorReads >> simp []),
    (rw [CL_Model_emptyLfp_def] >>
     irule (Q.SPECL [false_val, false_env, false_cv, false_caps]
               (UNDISCH (Q.SPEC `L` CL_Model_lfp0_reads))) >>
     simp ([false_install_find, CL_falseI_def, CL_Verify_denote_sort, CL_Level_eval_def] @
           false_cv_simps))
  ]
QED
