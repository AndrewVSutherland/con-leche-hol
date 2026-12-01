Theory CL3_Verify_Extend_RecsTy_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CLT_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CLT_Kernel_Expr CL3_Verify_Extend_Recs_1 CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SwapPairTy  Verify_Extend_RecsTy.lean:22 *)
Definition CL_SwapPairTy_def:
  (CL_SwapPairTy : CL_ConstantInfo -> CL_ConstantInfo -> bool) (c0:CL_ConstantInfo) (c3:CL_ConstantInfo) <=>
    c0 = c3 \/
    (?(cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rules':CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cv mI rP isK rules /\
       c3 = CL_ConstantInfo_recInfo cv' mI rP isK rules' /\
       cv'.name = cv.name /\
       cv'.levelParams = cv.levelParams /\
       ~CL_reservedRecName cv.name)
End
(* Lean: ConLeche.SwapTyList  Verify_Extend_RecsTy.lean:29 *)
Inductive CL_SwapTyList:
[CL_SwapTyList_nil:]
  (CL_SwapTyList [] [])
[CL_SwapTyList_cons:]
  (!(c0:CL_ConstantInfo) (c3:CL_ConstantInfo) (rest0:CL_ConstantInfo list) (rest3:CL_ConstantInfo list).
     CL_SwapPairTy c0 c3 /\ CL_SwapTyList rest0 rest3 ==> CL_SwapTyList (c0 :: rest0) (c3 :: rest3))
End
(* Lean: ConLeche.SwapTyList.of_eq  Verify_Extend_RecsTy.lean:36 *)
Theorem CL_SwapTyList_of_eq:
  !(l:CL_ConstantInfo list). CL_SwapTyList l l
Proof
  Induct >> simp [CL_SwapTyList_rules, CL_SwapPairTy_def]
QED
(* Lean: ConLeche.SwapPairTy.name_eq  Verify_Extend_RecsTy.lean:40 *)
Theorem CL_SwapPairTy_name_eq:
  !(c0:CL_ConstantInfo) (c3:CL_ConstantInfo).
    CL_SwapPairTy c0 c3 ==> CL_ConstantInfo_name c0 = CL_ConstantInfo_name c3
Proof
  rw [CL_SwapPairTy_def, CL_ConstantInfo_name_def,
      CL_ConstantInfo_toConstantVal_def] >> fs [CL_ConstantInfo_toConstantVal_def]
QED
(* Lean: ConLeche.swapTy_find?_corr  Verify_Extend_RecsTy.lean:46 *)
Theorem CL_swapTy_findQ_corr:
  !(ts:CL_ProjTable list) (consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list).
    CL_SwapTyList consts0 consts3 ==>
    (!(n:CL_Name).
       CL_Env_findQ <| consts := consts3 ; tables := ts |> n =
         CL_Env_findQ <| consts := consts0 ; tables := ts |> n \/
       (?(cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rules':CL_RecRule list).
          CL_Env_findQ <| consts := consts0 ; tables := ts |> n =
            SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
          CL_Env_findQ <| consts := consts3 ; tables := ts |> n =
            SOME (CL_ConstantInfo_recInfo cv' mI rP isK rules') /\
          cv'.name = cv.name /\
          cv'.levelParams = cv.levelParams /\
          cv.name = n /\
          ~CL_reservedRecName cv.name))
Proof
  gen_tac >> ho_match_mp_tac CL_SwapTyList_ind >>
  simp [CL_Env_findQ_def, FIND_thm] >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  drule CL_SwapPairTy_name_eq >> disch_tac >>
  Cases_on `CL_ConstantInfo_name c3 = n` >> fs [] >>
  fs [CL_SwapPairTy_def] >>
  gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac []
QED
(* Lean: ConLeche.swapTy_mem_corr  Verify_Extend_RecsTy.lean:89 *)
Theorem CL_swapTy_mem_corr:
  !(consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list).
    CL_SwapTyList consts0 consts3 ==>
    (!(c3:CL_ConstantInfo).
       MEM c3 consts3 ==> (?(c0:CL_ConstantInfo). MEM c0 consts0 /\ CL_SwapPairTy c0 c3))
Proof
  ho_match_mp_tac CL_SwapTyList_ind >> simp [] >> metis_tac []
QED

Theorem CL_SwapTy_reserved_guards:
  CL_reservedRecName CL_natName /\
  CL_reservedRecName CL_natZeroName /\
  CL_reservedRecName CL_natSuccName /\
  CL_reservedRecName CL_stringName /\
  CL_reservedRecName CL_stringOfListName /\
  CL_reservedRecName CL_listName /\
  CL_reservedRecName CL_listNilName /\
  CL_reservedRecName CL_listConsName /\
  CL_reservedRecName CL_charName /\
  CL_reservedRecName CL_charOfNatName /\
  CL_reservedRecName CL_boolTrueName /\
  CL_reservedRecName CL_boolFalseName
Proof
  simp [CL_reservedRecName_def, CL_litGuardNames_def]
QED

Theorem CL_SwapTy_congr_of_find:
  !env0 env3.
    (!n. CL_Env_findQ env3 n = CL_Env_findQ env0 n \/
         ?cv cv' mI rP isK rules rules'.
           CL_Env_findQ env0 n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
           CL_Env_findQ env3 n = SOME (CL_ConstantInfo_recInfo cv' mI rP isK rules') /\
           cv'.levelParams = cv.levelParams /\ cv.name = n /\
           ~CL_reservedRecName cv.name) ==>
    env0.tables = env3.tables ==> CL_SwapCongr env0 env3
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  ‘!n. CL_reservedRecName n ==> CL_Env_findQ env0 n = CL_Env_findQ env3 n’ by
    (gen_tac >> disch_tac >>
     qpat_x_assum ‘!n. _ \/ _’ (qspec_then ‘n’ strip_assume_tac) >> gvs []) >>
  ‘!n. IS_SOME (CL_Env_findQ env0 n) = IS_SOME (CL_Env_findQ env3 n)’ by
    (gen_tac >> qpat_x_assum ‘!n. _ \/ _’ (qspec_then ‘n’ strip_assume_tac) >> gvs []) >>
  ‘CL_natLitSupported env0 = CL_natLitSupported env3’ by
    asm_simp_tac bool_ss [CL_natLitSupported_def, CL_SwapTy_reserved_guards] >>
  REWRITE_TAC [CL_SwapCongr_def] >> rpt conj_tac
  >- (gen_tac >> qpat_x_assum ‘!n. _ \/ _’ (qspec_then ‘n’ strip_assume_tac) >>
      gvs [CL_ConstantInfo_toConstantVal_def])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- asm_simp_tac bool_ss [CL_strLitSupported_def, CL_SwapTy_reserved_guards]
  >- (gen_tac >>
      asm_simp_tac bool_ss [CL_natOpGuard_def, EVERY_MEM, CL_SwapTy_reserved_guards])
  >- (rpt gen_tac >> disch_tac >> disch_tac >>
      qpat_x_assum ‘!n. _ \/ _’ (qspec_then ‘n’ strip_assume_tac) >> gvs [] >>
      metis_tac [])
  >- (rpt gen_tac >> disch_tac >> disch_tac >>
      qpat_x_assum ‘!n. _ \/ _’ (qspec_then ‘n’ strip_assume_tac) >> gvs [] >>
      metis_tac [])
  >- first_assum ACCEPT_TAC
QED
(* Lean: ConLeche.SwapTyList.congr  Verify_Extend_RecsTy.lean:105 *)
Theorem CL_SwapTyList_congr:
  !(consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list) (ts:CL_ProjTable list).
    CL_SwapTyList consts0 consts3 ==>
    CL_SwapCongr <| consts := consts0 ; tables := ts |> <| consts := consts3 ; tables := ts |>
Proof
  rpt gen_tac >> strip_tac >> irule CL_SwapTy_congr_of_find >> simp [] >>
  gen_tac >> qspecl_then [‘ts’, ‘consts0’, ‘consts3’] mp_tac CL_swapTy_findQ_corr >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘n’ strip_assume_tac) >> gvs [] >> metis_tac []
QED
(* Lean: ConLeche.SwapTyList.congrEnv  Verify_Extend_RecsTy.lean:168 *)
Theorem CL_SwapTyList_congrEnv:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapTyList env0.consts env3.consts ==> env3.tables = env0.tables ==> CL_SwapCongr env0 env3
Proof
  rpt gen_tac >>
  STRUCT_CASES_TAC (Q.SPEC ‘env0’ CL_Env_literal_nchotomy) >>
  STRUCT_CASES_TAC (Q.SPEC ‘env3’ CL_Env_literal_nchotomy) >> simp [] >>
  rpt strip_tac >> gvs [] >> irule CL_SwapTyList_congr >> first_assum ACCEPT_TAC
QED
(* Lean: ConLeche.swapTy_find?_corrEnv  Verify_Extend_RecsTy.lean:176 *)
Theorem CL_swapTy_findQ_corrEnv:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapTyList env0.consts env3.consts ==>
    (!(n:CL_Name).
       CL_Env_findQ env3 n = CL_Env_findQ env0 n \/
       (?(cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rules':CL_RecRule list).
          CL_Env_findQ env0 n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
          CL_Env_findQ env3 n = SOME (CL_ConstantInfo_recInfo cv' mI rP isK rules') /\
          cv'.name = cv.name /\
          cv'.levelParams = cv.levelParams /\
          cv.name = n /\
          ~CL_reservedRecName cv.name))
Proof
  rpt gen_tac >>
  STRUCT_CASES_TAC (Q.SPEC ‘env0’ CL_Env_literal_nchotomy) >>
  STRUCT_CASES_TAC (Q.SPEC ‘env3’ CL_Env_literal_nchotomy) >> simp [] >> strip_tac >>
  drule (Q.SPEC ‘[]’ CL_swapTy_findQ_corr) >> simp [CL_Env_findQ_def]
QED
