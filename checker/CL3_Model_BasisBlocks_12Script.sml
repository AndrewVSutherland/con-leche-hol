Theory CL3_Model_BasisBlocks_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_Basis_Nat CLT_Verify_EnvPreds CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Env CLT_Verify_EnvWF
  CLT_Kernel_Level CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_EnvPreds_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Semantics_Decl_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Semantics_BasisRules_1 CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2
  CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5 CL3_Model_BasisBlocks_6
  CL3_Model_BasisBlocks_7 CL3_Model_BasisBlocks_8 CL3_Model_BasisBlocks_9 CL3_Model_BasisBlocks_10
  CL3_Model_BasisBlocks_11 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val nat_block_defs =
  [CL_natI_def, CL_natA_def, CL_natZeroA_def, CL_natSuccA_def, CL_natRecA_def,
   CL_natT_def, CL_natRecMotive_def, CL_natRecSucc_def,
   CL_BasisDSL_type1_def, CL_BasisDSL_pi_def, CL_BasisDSL_piI_def,
   CL_BasisDSL_lm_def, CL_BasisDSL_cnst_def, CL_BasisDSL_u_def,
   CL_BasisDSL_srt_def, CL_BasisDSL_bv_def,
   CL_BasisDSL_rule_def, CL_BasisDSL_ap2_def, CL_BasisDSL_ap4_def];

Theorem nat_block_names[local]:
  CL_ConstantInfo_name CL_natI = CL_natName /\
  CL_ConstantInfo_name CL_natZeroA = CL_natZeroName /\
  CL_ConstantInfo_name CL_natSuccA = CL_natSuccName /\
  CL_ConstantInfo_name CL_natRecA = CL_Name_str CL_natName (CL_Str "rec")
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_natI_def, CL_natA_def, CL_natZeroA_def, CL_natSuccA_def, CL_natRecA_def]
QED

val nat_block_name_defs =
  [CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
   CL_stringName_def, CL_stringOfListName_def, CL_listName_def,
   CL_listNilName_def, CL_listConsName_def, CL_charName_def,
   CL_charOfNatName_def, CL_Str_11];

Theorem nat_block_lit_shapes[local]:
  CL_litShapeOk CL_natI /\ CL_litShapeOk CL_natZeroA /\
  CL_litShapeOk CL_natSuccA /\ CL_litShapeOk CL_natRecA
Proof
  simp (CL_litShapeOk_def :: nat_block_names :: nat_block_name_defs) >> EVAL_TAC
QED

val nat_block_name_terms =
  [``CL_natName``, ``CL_natZeroName``, ``CL_natSuccName``,
   ``CL_Name_str CL_natName (CL_Str "rec")``];
val nat_block_neqs = List.concat
  (map (fn n => List.mapPartial (fn m =>
     if aconv n m then NONE else SOME (SIMP_CONV (srw_ss()) nat_block_name_defs (mk_eq (n,m)))) nat_block_name_terms)
   nat_block_name_terms);

val nat_block_wf_defs = nat_block_defs @
  [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def,
   CL_ConstantInfo_toConstantVal_def, CL_Expr_constsResolve_def,
   CL_Expr_hasFvar_def, CL_Expr_allLevelParamsDefined_def,
   CL_Level_allParamsDefined_def, CL_Expr_looseBVarsBounded_def,
   CL_Expr_piResult_def, CL_Expr_getAppFn_def, CL_Expr_stripLams_def];

Theorem nat_block_conditions_I[local]:
  !ev. CL_litShapeOk CL_natI /\ CL_ConstWF ev CL_natI /\
       CL_IndWF CL_natI /\ CL_CtorWF CL_natI /\ CL_RuleWF CL_natI
Proof
  PURE_REWRITE_TAC [nat_block_lit_shapes] >> simp nat_block_wf_defs >> EVAL_TAC
QED

Theorem nat_block_conditions_ctors[local]:
  !ev. IS_SOME (CL_Env_findQ ev CL_natName) ==>
       (CL_litShapeOk CL_natZeroA /\ CL_ConstWF ev CL_natZeroA /\
        CL_IndWF CL_natZeroA /\ CL_CtorWF CL_natZeroA /\ CL_RuleWF CL_natZeroA) /\
       (CL_litShapeOk CL_natSuccA /\ CL_ConstWF ev CL_natSuccA /\
        CL_IndWF CL_natSuccA /\ CL_CtorWF CL_natSuccA /\ CL_RuleWF CL_natSuccA)
Proof
  PURE_REWRITE_TAC [nat_block_lit_shapes] >> rw [] >> simp nat_block_wf_defs >> EVAL_TAC
QED

Theorem nat_block_conditions_rec[local]:
  !ev. IS_SOME (CL_Env_findQ ev CL_natName) /\
       IS_SOME (CL_Env_findQ ev CL_natZeroName) /\
       IS_SOME (CL_Env_findQ ev CL_natSuccName) /\
       IS_SOME (CL_Env_findQ ev (CL_Name_str CL_natName (CL_Str "rec"))) ==>
       CL_litShapeOk CL_natRecA /\ CL_ConstWF ev CL_natRecA /\
       CL_IndWF CL_natRecA /\ CL_CtorWF CL_natRecA /\ CL_RuleWF CL_natRecA
Proof
  PURE_REWRITE_TAC [nat_block_lit_shapes] >>
  rw [] >> simp (nat_block_wf_defs @ [DISJ_IMP_THM, FORALL_AND_THM]) >>
  rw [] >> gvs nat_block_wf_defs >> EVAL_TAC
QED

Theorem nat_block_trans[local]:
  !mid exm L env mp ex dst exd.
    CL_SetTheory L /\
    CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) /\
    CL_Model_CoverTo L env mp ex mid exm /\
    (!mp1. CL_Model_EnvModel L mid (FST mp1) /\ CL_Model_EnvModelM L mid (FST mp1) (SND mp1) ==>
           CL_Model_CoverTo L mid mp1 exm dst exd) ==>
    CL_Model_CoverTo L env mp ex dst exd
Proof
  metis_tac [CL_Model_CoverTo_trans]
QED

val nat_block_lookups = nat_block_neqs @ [CL_Env_findQ_def, FIND_thm, nat_block_names];

(* Lean: ConLeche.Model.declBasisPB_natK  Model_BasisBlocks.lean:1435 *)
Theorem CL_Model_declBasisPB_natK:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env1:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Semantics_BasisInstallRun env (CL_BasisKind_installed CL_BasisKind_natK) env1 ==>
       CL_Model_CoverStep L env mp env1)
Proof
  rw [CL_BasisKind_installed_def, CL_Semantics_BasisInstallRun_def,
      nat_block_names, IS_NONE_EQ_NONE, CL_Model_CoverStep_def] >>
  qabbrev_tac `envN = <|consts := CL_natI::env.consts; tables := env.tables|>` >>
  qabbrev_tac `envZ = <|consts := CL_natZeroA::envN.consts; tables := envN.tables|>` >>
  qabbrev_tac `envS = <|consts := CL_natSuccA::envZ.consts; tables := envZ.tables|>` >>
  qabbrev_tac `envR = <|consts := CL_natRecA::envS.consts; tables := envS.tables|>` >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_EnvWF envN` by
    (simp [Abbr `envN`] >> irule CL_EnvWF_cons >>
     simp [nat_block_conditions_I]) >>
  `CL_EnvWF envZ` by
    (simp [Abbr `envZ`] >> irule CL_EnvWF_cons >>
     mp_tac (Q.SPEC `<|consts := CL_natZeroA::envN.consts; tables := envN.tables|>`
       nat_block_conditions_ctors) >>
     impl_tac >- simp (nat_block_lookups @ [Abbr `envN`]) >> simp []) >>
  `CL_EnvWF envS` by
    (simp [Abbr `envS`] >> irule CL_EnvWF_cons >>
     mp_tac (Q.SPEC `<|consts := CL_natSuccA::envZ.consts; tables := envZ.tables|>`
       nat_block_conditions_ctors) >>
     impl_tac >- simp (nat_block_lookups @ [Abbr `envZ`, Abbr `envN`]) >> simp []) >>
  `CL_EnvWF envR` by
    (simp [Abbr `envR`] >> irule CL_EnvWF_cons >>
     mp_tac (Q.SPEC `<|consts := CL_natRecA::envS.consts; tables := envS.tables|>`
       nat_block_conditions_rec) >>
     impl_tac >- simp (nat_block_lookups @ [Abbr `envS`, Abbr `envZ`, Abbr `envN`]) >> simp []) >>
  sg `CL_Model_CoverTo L env mp [] envR []`
  >- (match_mp_tac (Q.SPECL [`envN`, `[CL_natName]`] nat_block_trans) >> simp [] >>
      conj_tac
      >- (simp [Abbr `envN`] >> irule CL_Model_extendNat >>
          gvs (nat_block_lookups @ [CL_natLitSupported_def, CL_natZeroOk_def])) >>
      rpt strip_tac >>
      match_mp_tac (Q.SPECL [`envZ`, `[CL_natName]`] nat_block_trans) >> simp [] >>
      conj_tac
      >- (simp [Abbr `envZ`] >> irule CL_Model_extendNatZero >>
          gvs (nat_block_lookups @ [Abbr `envN`, CL_natLitSupported_def, CL_natSuccOk_def])) >>
      rpt strip_tac >>
      match_mp_tac (Q.SPECL [`envS`, `[]`] nat_block_trans) >> simp [] >>
      conj_tac
      >- (simp [Abbr `envS`] >> irule CL_Model_extendNatSucc >>
          gvs (nat_block_lookups @ [Abbr `envZ`, Abbr `envN`])) >>
      rpt strip_tac >> simp [Abbr `envR`] >> irule CL_Model_extendNatRec >>
      gvs (nat_block_lookups @ [Abbr `envS`, Abbr `envZ`, Abbr `envN`])) >>
  fs [Abbr `envR`, Abbr `envS`, Abbr `envZ`, Abbr `envN`]
QED
