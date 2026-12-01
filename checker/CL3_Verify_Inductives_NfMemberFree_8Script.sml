Theory CL3_Verify_Inductives_NfMemberFree_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Kernel_Expr
  CL_Verify_EnvGuards_1 CL_Verify_EnvWF_1 CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT3_Kernel_Inductives_BlockTail CLT_Kernel_ExprOps CL_Kernel_Name_1 CLT_Kernel_Level
  CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3 CL3_Verify_Inductives_NfMemberFree_4
  CL3_Verify_Inductives_NfMemberFree_5 CL3_Verify_Inductives_NfMemberFree_6
  CL3_Verify_Inductives_NfMemberFree_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_nf_formers_env_resolve:
  CL_EnvWF env ==>
  ((!n ci. CL_Env_findQ env n = SOME ci ==>
           CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type) /\
   (!n cv v hint. CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
                 CL_Expr_constsResolve env v) /\
   (!n cv mI rP isK rules r.
      CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
      MEM r rules ==> CL_Expr_constsResolve env r.rhs))
Proof
  strip_tac >>
  `!n c. CL_Env_findQ env n = SOME c ==> CL_ConstWF env c` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  rpt conj_tac >> rpt strip_tac >>
  qpat_x_assum `!n c. CL_Env_findQ env n = SOME c ==> _` drule >>
  simp [CL_ConstWF_def] >> metis_tac []
QED

Theorem CL_nf_formers_proj_resolve:
  CL_EnvWF env /\ (envI:CL_Env).tables = env.tables /\
  CL_Env_findProjQ envI n i = SOME entry ==>
  CL_Expr_constsResolve env entry.body
Proof
  strip_tac >> drule CL_Env_findProjQ_some >> strip_tac >> gvs [] >>
  drule CL_Env_findTableQ_mem >> strip_tac >>
  `CL_TableWF env tbl` by metis_tac [CL_EnvWF_def] >>
  fs [CL_TableWF_def] >>
  fs [CL_ProjTable_entry_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

Theorem CL_nf_formers_guarded_name:
  (!n. MEM n names ==>
       ?cv caps. CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\
        (MEM n CL_declinedAtDefinition ==>
         ?s. CL_Expr_piResult cv.type = CL_Expr_sort s)) ==>
  MEM n CL_declinedAtDefinition /\
  CL_Env_findQ envI n = SOME ci /\
  (!s. CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s) ==>
  ~MEM n names
Proof
  rpt strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp [] >>
  rpt strip_tac >> gvs [CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

Theorem CL_nf_formers_string_names:
  (!n. MEM n names ==>
       ?cv caps. CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\
        (MEM n CL_declinedAtDefinition ==>
         ?s. CL_Expr_piResult cv.type = CL_Expr_sort s)) /\
  (!n. ~MEM n names ==> CL_Env_findQ envI n = CL_Env_findQ env n) /\
  (!n. IS_SOME (CL_Env_findQ env n) ==> ~MEM n names) /\
  CL_EnvWF env /\ CL_strLitSupported envI ==>
  ~MEM CL_stringName names /\ ~MEM CL_stringOfListName names /\
  ~MEM CL_listNilName names /\ ~MEM CL_listConsName names /\
  ~MEM CL_charName names /\ ~MEM CL_charOfNatName names
Proof
  strip_tac >> fs [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ envI CL_stringOfListName` >> fs [CL_stringOfListTyOk_def |> CONJUNCT2] >>
  Cases_on `CL_Env_findQ envI CL_charOfNatName` >> fs [CL_charOfNatTyOk_def |> CONJUNCT2] >>
  Cases_on `CL_Env_findQ envI CL_listNilName` >> fs [CL_listNilTyOk_def |> CONJUNCT2] >>
  Cases_on `CL_Env_findQ envI CL_listConsName` >> fs [CL_listConsTyOk_def |> CONJUNCT2] >>
  drule CL_stringOfListTyOk_inv >> strip_tac >>
  drule CL_charOfNatTyOk_inv >> strip_tac >>
  `!a ci. MEM a CL_declinedAtDefinition /\ CL_Env_findQ envI a = SOME ci /\
          (!s. CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s) ==>
          ~MEM a names` by metis_tac [CL_nf_formers_guarded_name] >>
  `~MEM CL_stringOfListName names` by
    (qpat_x_assum `!a ci. _ ==> ~MEM a names` irule >>
     fs [CL_declinedAtDefinition_def, CL_Expr_piResult_def]) >>
  `~MEM CL_charOfNatName names` by
    (qpat_x_assum `!a ci. _ ==> ~MEM a names` irule >>
     fs [CL_declinedAtDefinition_def, CL_Expr_piResult_def]) >>
  `~MEM CL_listNilName names` by
    (drule CL_listNilTyOk_piResult >> strip_tac >>
     qpat_x_assum `!a ci. _ ==> ~MEM a names` irule >>
     fs [CL_declinedAtDefinition_def]) >>
  `~MEM CL_listConsName names` by
    (drule CL_listConsTyOk_piResult >> strip_tac >>
     qpat_x_assum `!a ci. _ ==> ~MEM a names` irule >>
     fs [CL_declinedAtDefinition_def]) >>
  `?ci. CL_Env_findQ env CL_stringOfListName = SOME ci /\
        (CL_ConstantInfo_toConstantVal ci).type =
          CL_Expr_forallE (CL_Expr_app (CL_Expr_const l1 us1) (CL_Expr_const CL_charName []))
            (CL_Expr_const CL_stringName [])` by metis_tac [] >>
  `CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type` by
    metis_tac [CL_nf_formers_env_resolve] >>
  qpat_x_assum `(CL_ConstantInfo_toConstantVal ci).type = _` (fn ty =>
    qpat_x_assum `CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal ci).type`
      (mp_tac o REWRITE_RULE [ty, CL_Expr_constsResolve_def])) >>
  metis_tac []
QED

(* Lean: ConLeche.whnfNamesFree_formers  Verify_Inductives_NfMemberFree.lean:1258 *)
Theorem CL_whnfNamesFree_formers:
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
       envI.tables = env.tables ==>
       ~MEM CL_boolTrueName names /\ ~MEM CL_boolFalseName names ==>
       (!(n:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ envI n = SOME c ==> CL_litShapeOk c) ==>
       CL_NatKinds env ==>
       (!(n:CL_Name). MEM n names ==> ~MEM n CL_reservedBasisNames) ==>
       CL_WhnfNamesFree envI names)
Proof
  rpt strip_tac >>
  `!n. MEM n names ==>
       ?cv caps. CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\
        (MEM n CL_declinedAtDefinition ==>
         ?s. CL_Expr_piResult cv.type = CL_Expr_sort s)` by
    metis_tac [CL_piResult_of_stripPis_sort] >>
  `!n. MEM n names ==> CL_Env_findQ env n = NONE` by metis_tac [] >>
  `!n. ~MEM n names ==> CL_Env_findQ envI n = CL_Env_findQ env n` by metis_tac [] >>
  `!n. IS_SOME (CL_Env_findQ env n) ==> ~MEM n names` by
    metis_tac [IS_SOME_EQ_NOT_NONE] >>
  `!e. CL_Expr_constsResolve env e ==> ~CL_Expr_occDeep names e` by
    metis_tac [CL_Expr_occDeep_of_constsResolve] >>
  `~MEM CL_natName names /\ ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names` by
    (rpt conj_tac >> strip_tac >>
     qpat_x_assum `!n. MEM n names ==> ~MEM n CL_reservedBasisNames` drule >>
     simp [CL_reservedBasisNames_def]) >>
  `CL_NatKinds envI` by
    (`CL_Env_findQ envI CL_natName = CL_Env_findQ env CL_natName /\
      CL_Env_findQ envI CL_natZeroName = CL_Env_findQ env CL_natZeroName /\
      CL_Env_findQ envI CL_natSuccName = CL_Env_findQ env CL_natSuccName` by metis_tac [] >>
     fs [CL_NatKinds_def]) >>
  qpat_x_assum `!n. MEM n names <=> _` kall_tac >>
  simp [CL_WhnfNamesFree_def] >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac [CL_nf_formers_env_resolve])
  >- (rpt strip_tac >> metis_tac [CL_nf_formers_env_resolve])
  >- (rpt strip_tac >> metis_tac [CL_nf_formers_env_resolve])
  >- (rpt strip_tac >> metis_tac [CL_nf_formers_proj_resolve])
  >- (rpt strip_tac >>
      qpat_x_assum `!n. MEM n names ==> ?cv caps.
        CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\ _` drule >>
      strip_tac >> gvs [])
  >- (strip_tac >> irule CL_nf_formers_string_names >>
      metis_tac [CL_strLitSupported_of_shapes])
QED
