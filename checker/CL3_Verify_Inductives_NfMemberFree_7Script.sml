Theory CL3_Verify_Inductives_NfMemberFree_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_PropWhen
  CLT_Kernel_Env CLT_Kernel_Level CL_Kernel_Name_1 CLT_Kernel_Basis_Names CL_Kernel_Expr_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3 CL3_Verify_Inductives_NfMemberFree_4
  CL3_Verify_Inductives_NfMemberFree_5 CL3_Verify_Inductives_NfMemberFree_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.occDeep_replaceFVars  Verify_Inductives_NfMemberFree.lean:1100 *)
Theorem CL_Expr_occDeep_replaceFVars:
  !(names:CL_Name list) (f:num -> CL_Expr option).
    (!(i:num) (x:CL_Expr). f i = SOME x ==> ~CL_Expr_occDeep names x) ==>
    (!(e:CL_Expr). ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_Expr_replaceFVars f e))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_occDeep_def, CL_Option_getD_def] >>
  rpt strip_tac >> TRY BasicProvers.FULL_CASE_TAC >> gvs [CL_Expr_occDeep_def] >> metis_tac []
QED

Theorem nfMemberFree_mem_of_oEL:
  !xs i x. oEL i xs = SOME x ==> MEM x xs
Proof
  simp [oEL_EQ_EL] >> metis_tac [EL_MEM]
QED

(* Lean: ConLeche.nestCrest_occDeep  Verify_Inductives_NfMemberFree.lean:1126 *)
Theorem CL_nestCrest_occDeep:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (cty:CL_Expr) (crest:CL_Expr) (A:CL_Expr).
    CL_nestCrest names us ds holes cty = SOME crest ==>
    ~CL_Expr_hasFvar cty ==>
    CL_nestCanonCrest names us (LENGTH ds) cty = SOME A ==>
    ~CL_Expr_nestOcc names 0 0 A ==>
    (!(x:CL_Expr). MEM x ds ==> ~CL_Expr_occDeep names x) ==>
    (!(x:CL_Expr). MEM x holes ==> ~CL_Expr_occDeep names x) ==>
    ~CL_Expr_occDeep names crest
Proof
  rpt gen_tac >> ntac 6 disch_tac >> gvs [CL_nestCrest_def] >>
  `~CL_Expr_occDeep names A` by
    metis_tac [CL_Expr_occDeep_of_nestOcc_annOcc, CL_nestCanonCrest_annOcc] >>
  irule CL_Expr_occDeep_replaceFVars >> simp [] >>
  rpt gen_tac >> simp [CL_nestKeyMap_def] >>
  IF_CASES_TAC >> metis_tac [nfMemberFree_mem_of_oEL]
QED

(* Lean: ConLeche.piResult_of_stripPis_sort  Verify_Inductives_NfMemberFree.lean:1150 *)
Theorem CL_piResult_of_stripPis_sort:
  !(n:num) (e:CL_Expr) (bs:CL_Expr list) (s:CL_Level).
    CL_Expr_stripPis n e = SOME (bs, CL_Expr_sort s) ==> CL_Expr_piResult e = CL_Expr_sort s
Proof
  Induct_on `n` >> Cases_on `e` >>
  simp [CL_Expr_stripPis_def, CL_Expr_piResult_def, EXISTS_PROD] >>
  metis_tac []
QED

(* Lean: ConLeche.formerZ_of_stripPis  Verify_Inductives_NfMemberFree.lean:1168 *)
Theorem CL_formerZ_of_stripPis:
  !(cv:CL_ConstantVal) (n:num) (bs:CL_Expr list) (s:CL_Level).
    CL_Expr_stripPis n cv.type = SOME (bs, CL_Expr_sort s) ==> CL_formerZ cv = CL_Level_zeronessOf s
Proof
  rpt strip_tac >> drule CL_piResult_of_stripPis_sort >>
  simp [CL_formerZ_def, CL_formerResSort_def]
QED

(* Lean: ConLeche.Expr.occDeep_of_constsResolve  Verify_Inductives_NfMemberFree.lean:1175 *)
Theorem CL_Expr_occDeep_of_constsResolve:
  !(env:CL_Env) (names:CL_Name list).
    (!(n:CL_Name). MEM n names ==> CL_Env_findQ env n = NONE) ==>
    (!(e:CL_Expr). CL_Expr_constsResolve env e ==> ~CL_Expr_occDeep names e)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_constsResolve_def, CL_Expr_occDeep_def, IS_SOME_EQ_NOT_NONE] >>
  metis_tac []
QED

(* Lean: ConLeche.stringOfListTyOk_inv  Verify_Inductives_NfMemberFree.lean:1211 *)
Theorem CL_stringOfListTyOk_inv:
  !(ci:CL_ConstantInfo).
    CL_stringOfListTyOk (SOME ci) ==>
    (?(l1:CL_Name) (us1:CL_Level list).
       (CL_ConstantInfo_toConstantVal ci).type =
         CL_Expr_forallE (CL_Expr_app (CL_Expr_const l1 us1) (CL_Expr_const CL_charName []))
           (CL_Expr_const CL_stringName []))
Proof
  rw [CL_stringOfListTyOk_def, CasePreds ["CL_Expr", "list"]]
QED

(* Lean: ConLeche.charOfNatTyOk_inv  Verify_Inductives_NfMemberFree.lean:1223 *)
Theorem CL_charOfNatTyOk_inv:
  !(ci:CL_ConstantInfo).
    CL_charOfNatTyOk (SOME ci) ==>
    (CL_ConstantInfo_toConstantVal ci).type =
      CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_charName [])
Proof
  rw [CL_charOfNatTyOk_def, CasePreds ["CL_Expr", "list"]]
QED

(* Lean: ConLeche.listNilTyOk_piResult  Verify_Inductives_NfMemberFree.lean:1234 *)
Theorem CL_listNilTyOk_piResult:
  !(ci:CL_ConstantInfo).
    CL_listNilTyOk (SOME ci) ==>
    (!(s:CL_Level). CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s)
Proof
  rw [CL_listNilTyOk_def, CasePreds ["CL_Expr", "list"]] >>
  simp [CL_Expr_piResult_def]
QED

(* Lean: ConLeche.listConsTyOk_piResult  Verify_Inductives_NfMemberFree.lean:1246 *)
Theorem CL_listConsTyOk_piResult:
  !(ci:CL_ConstantInfo).
    CL_listConsTyOk (SOME ci) ==>
    (!(s:CL_Level). CL_Expr_piResult (CL_ConstantInfo_toConstantVal ci).type <> CL_Expr_sort s)
Proof
  rw [CL_listConsTyOk_def, CasePreds ["CL_Expr", "list"]] >>
  simp [CL_Expr_piResult_def]
QED
