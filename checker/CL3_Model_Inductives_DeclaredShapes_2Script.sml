Theory CL3_Model_Inductives_DeclaredShapes_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_Inductives_BlockTail CLT_Kernel_ExprOps CLT_Verify_EnvWF
  CL_Kernel_Name_1 CLT_Kernel_Level CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3 CL3_Verify_Inductives_NfMemberFree_4
  CL3_Verify_Inductives_NfMemberFree_5 CL3_Verify_Inductives_NfMemberFree_6
  CL3_Verify_Inductives_NfMemberFree_7 CL3_Verify_Inductives_NfMemberFree_8
  CL3_Model_Inductives_DeclaredShapes_1 CL_Verify_EnvWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem block_shape_string[local]:
  !ci s. CL_stringOfListTyOk (SOME ci) ==>
    CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s
Proof
  rw [CL_stringOfListTyOk_def] >> rpt (BasicProvers.PURE_FULL_CASE_TAC >> gvs [CL_Expr_piResult_def]) >>
  gvs [CL_Expr_piResult_def]
QED

Theorem block_shape_nil[local]:
  !ci s. CL_listNilTyOk (SOME ci) ==>
    CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s
Proof
  rw [CL_listNilTyOk_def] >> rpt (BasicProvers.PURE_FULL_CASE_TAC >> gvs [CL_Expr_piResult_def]) >>
  gvs [CL_Expr_piResult_def]
QED

Theorem block_shape_cons[local]:
  !ci s. CL_listConsTyOk (SOME ci) ==>
    CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s
Proof
  rw [CL_listConsTyOk_def] >> rpt (BasicProvers.PURE_FULL_CASE_TAC >> gvs [CL_Expr_piResult_def]) >>
  gvs [CL_Expr_piResult_def]
QED

Theorem block_shape_charOfNat[local]:
  !oc. CL_charOfNatTyOk oc ==>
    ?ci. oc = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).type =
      CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_charName [])
Proof
  Cases >> rw [CL_charOfNatTyOk_def] >> rpt (BasicProvers.PURE_FULL_CASE_TAC >> gvs [CL_Expr_piResult_def]) >> gvs []
QED

Theorem block_full_consts_resolve[local]:
  !env n ci. CL_EnvWF env /\ CL_Env_findQ env n = SOME ci ==>
    CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type
Proof
  rw [] >> drule CL_Env_findQ_mem >>
  fs [CL_EnvWF_def, CL_ConstWF_def]
QED

Theorem block_piResult_of_stripPis_sort[local]:
  !k e bs s. CL_Expr_stripPis k e = SOME (bs, CL_Expr_sort s) ==>
    CL_Expr_piResult e = CL_Expr_sort s
Proof
  Induct_on `k`
  >- simp [CL_Expr_stripPis_def, CL_Expr_piResult_def] >>
  Cases >> simp [CL_Expr_stripPis_def, CL_Expr_piResult_def, OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> rename1 `CL_Expr_stripPis k body = SOME p` >>
  PairCases_on `p` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockMembers_notLit  Model_Inductives_DeclaredShapes.lean:164 *)
Theorem CL_Model_blockMembers_notLit:
  !(env:CL_Env) (envI:CL_Env).
    CL_EnvWF env ==>
    (!(formers:CL_ConstantVal list) (names:CL_Name list).
       (!(n:CL_Name). MEM n names <=> (?(cvTb:CL_ConstantVal). MEM cvTb formers /\ cvTb.name = n)) ==>
       (!(cvTb:CL_ConstantVal).
          MEM cvTb formers ==>
          (?(cvS:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ envI cvTb.name = SOME (CL_ConstantInfo_indInfo cvS caps) /\
             (MEM cvTb.name CL_declinedAtDefinition ==>
              (?(k:num) (bs:CL_Expr list) (s:CL_Level).
                 CL_Expr_stripPis k cvS.type = SOME (bs, CL_Expr_sort s))))) ==>
       (!(cvTb:CL_ConstantVal). MEM cvTb formers ==> CL_Env_findQ env cvTb.name = NONE) ==>
       (!(n:CL_Name).
          (!(cvTb:CL_ConstantVal). MEM cvTb formers ==> cvTb.name <> n) ==>
          CL_Env_findQ envI n = CL_Env_findQ env n) ==>
       (CL_natLitSupported envI ==> ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) /\
       (CL_strLitSupported envI ==>
        ~MEM CL_stringOfListName names /\
        ~MEM CL_listNilName names /\
        ~MEM CL_listConsName names /\
        ~MEM CL_charName names /\
        ~MEM CL_charOfNatName names))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `!n. MEM n names ==>
       ?cv caps. CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\
         (MEM n CL_declinedAtDefinition ==>
           ?s. CL_Expr_piResult (CL_ConstantInfo_toConstantVal
                       (CL_ConstantInfo_indInfo cv caps)).type = CL_Expr_sort s) /\
         CL_Env_findQ env n = NONE` by
    (rpt strip_tac >>
     `?cvTb. MEM cvTb formers /\ cvTb.name = n` by metis_tac [] >>
     qpat_x_assum `!cvTb. MEM cvTb formers ==> ?cvS caps. _`
       (drule_then strip_assume_tac) >>
     qexistsl_tac [`cvS`, `caps`] >>
     gvs [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac [block_piResult_of_stripPis_sort]) >>
  conj_tac
  >- (simp [CL_natLitSupported_def] >> strip_tac >> conj_tac >> CCONTR_TAC >> fs [] >|
      [`?cv caps. CL_Env_findQ envI CL_natZeroName =
                   SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
       fs [CL_natZeroOk_def],
       `?cv caps. CL_Env_findQ envI CL_natSuccName =
                   SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
       fs [CL_natSuccOk_def]]) >>
  simp [CL_strLitSupported_def] >> strip_tac >>
  `!n. MEM n names /\ MEM n CL_declinedAtDefinition ==>
       ?cv caps s. CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\
         CL_Expr_piResult (CL_ConstantInfo_toConstantVal
                     (CL_ConstantInfo_indInfo cv caps)).type = CL_Expr_sort s` by
    metis_tac [] >>
  `~MEM CL_stringOfListName names` by
    (CCONTR_TAC >> fs [] >> `MEM CL_stringOfListName CL_declinedAtDefinition` by
       simp [CL_declinedAtDefinition_def] >>
     metis_tac [block_shape_string]) >>
  `~MEM CL_listNilName names` by
    (CCONTR_TAC >> fs [] >> `MEM CL_listNilName CL_declinedAtDefinition` by
       simp [CL_declinedAtDefinition_def] >>
     metis_tac [block_shape_nil]) >>
  `~MEM CL_listConsName names` by
    (CCONTR_TAC >> fs [] >> `MEM CL_listConsName CL_declinedAtDefinition` by
       simp [CL_declinedAtDefinition_def] >>
     metis_tac [block_shape_cons]) >>
  qpat_x_assum `CL_charOfNatTyOk _` (mp_tac o MATCH_MP block_shape_charOfNat) >>
  strip_tac >>
  `~MEM CL_charOfNatName names` by
    (CCONTR_TAC >> fs [] >> `MEM CL_charOfNatName CL_declinedAtDefinition` by
       simp [CL_declinedAtDefinition_def] >>
     `?cv caps s. CL_Env_findQ envI CL_charOfNatName =
                     SOME (CL_ConstantInfo_indInfo cv caps) /\
          CL_Expr_piResult (CL_ConstantInfo_toConstantVal
                    (CL_ConstantInfo_indInfo cv caps)).type = CL_Expr_sort s` by
       metis_tac [] >>
     gvs [CL_Expr_piResult_def]) >>
  `CL_Env_findQ env CL_charOfNatName = SOME ci` by metis_tac [] >>
  `CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type` by
    metis_tac [block_full_consts_resolve] >>
  `IS_SOME (CL_Env_findQ env CL_charName)` by
    (qpat_x_assum `(CL_ConstantInfo_toConstantVal ci).type = _` (fn th =>
       qpat_x_assum `CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type`
         (mp_tac o REWRITE_RULE [th])) >>
     simp [CL_Expr_constsResolve_def]) >>
  simp [] >> CCONTR_TAC >> fs [] >>
  `CL_Env_findQ env CL_charName = NONE` by metis_tac [] >> fs []
QED
