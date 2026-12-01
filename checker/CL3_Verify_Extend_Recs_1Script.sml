Theory CL3_Verify_Extend_Recs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CLT_Kernel_Basis_Names
  CLT_Kernel_Expr CLT3_Kernel_CoreDefs CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SwapPairSh  Verify_Extend_Recs.lean:34 *)
Definition CL_SwapPairSh_def:
  (CL_SwapPairSh : CL_ConstantInfo -> CL_ConstantInfo -> bool) (c0:CL_ConstantInfo) (c3:CL_ConstantInfo) <=>
    c0 = c3 \/
    (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cv mI rP F [] /\ c3 = CL_ConstantInfo_recInfo cv mI rP isK rules)
End

(* Lean: ConLeche.SwapShList  Verify_Extend_Recs.lean:40 *)
Inductive CL_SwapShList:
[CL_SwapShList_nil:]
  (CL_SwapShList [] [])
[CL_SwapShList_cons:]
  (!(c0:CL_ConstantInfo) (c3:CL_ConstantInfo) (rest0:CL_ConstantInfo list) (rest3:CL_ConstantInfo list).
     CL_SwapPairSh c0 c3 /\ CL_SwapShList rest0 rest3 ==> CL_SwapShList (c0 :: rest0) (c3 :: rest3))
End

(* Lean: ConLeche.SwapShList.of_eq  Verify_Extend_Recs.lean:47 *)
Theorem CL_SwapShList_of_eq:
  !(l:CL_ConstantInfo list). CL_SwapShList l l
Proof
  Induct >> simp [CL_SwapShList_nil] >>
  metis_tac [CL_SwapShList_cons, CL_SwapPairSh_def]
QED

(* Lean: ConLeche.SwapPairSh.name_eq  Verify_Extend_Recs.lean:51 *)
Theorem CL_SwapPairSh_name_eq:
  !(c0:CL_ConstantInfo) (c3:CL_ConstantInfo).
    CL_SwapPairSh c0 c3 ==> CL_ConstantInfo_name c0 = CL_ConstantInfo_name c3
Proof
  rw [CL_SwapPairSh_def, CL_ConstantInfo_name_def] >>
  simp [CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.swapSh_find?_corr  Verify_Extend_Recs.lean:57 *)
Theorem CL_swapSh_findQ_corr:
  !(ts:CL_ProjTable list) (consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list).
    CL_SwapShList consts0 consts3 ==>
    (!(n:CL_Name).
       CL_Env_findQ <| consts := consts3 ; tables := ts |> n =
         CL_Env_findQ <| consts := consts0 ; tables := ts |> n \/
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ <| consts := consts0 ; tables := ts |> n =
            SOME (CL_ConstantInfo_recInfo cv mI rP F []) /\
          CL_Env_findQ <| consts := consts3 ; tables := ts |> n =
            SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
          cv.name = n))
Proof
  gen_tac >> ho_match_mp_tac CL_SwapShList_ind >>
  simp [CL_Env_findQ_def, FIND_thm] >>
  rpt strip_tac >>
  drule CL_SwapPairSh_name_eq >> strip_tac >>
  simp [] >> IF_CASES_TAC >> simp [] >-
    gvs [CL_SwapPairSh_def, CL_ConstantInfo_name_def,
         CL_ConstantInfo_toConstantVal_def] >>
  first_x_assum (qspec_then `n` mp_tac) >> simp []
QED

(* Lean: ConLeche.swapSh_mem_corr  Verify_Extend_Recs.lean:101 *)
Theorem CL_swapSh_mem_corr:
  !(consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list).
    CL_SwapShList consts0 consts3 ==>
    (!(c3:CL_ConstantInfo).
       MEM c3 consts3 ==> (?(c0:CL_ConstantInfo). MEM c0 consts0 /\ CL_SwapPairSh c0 c3))
Proof
  ho_match_mp_tac CL_SwapShList_ind >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SwapCongr  Verify_Extend_Recs.lean:126 *)
Definition CL_SwapCongr_def:
  CL_SwapCongr (env0:CL_Env) (env3:CL_Env) <=>
    (!(n:CL_Name).
       OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams)
         (CL_Env_findQ env0 n) =
         OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams)
           (CL_Env_findQ env3 n)) /\
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env0 n) <=> IS_SOME (CL_Env_findQ env3 n)) /\
    (CL_natLitSupported env0 <=> CL_natLitSupported env3) /\
    (CL_strLitSupported env0 <=> CL_strLitSupported env3) /\
    (!(c:CL_Name). CL_natOpGuard env0 c <=> CL_natOpGuard env3 c) /\
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env3 n = SOME ci ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_Env_findQ env0 n = SOME ci) /\
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env0 n = SOME ci ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_Env_findQ env3 n = SOME ci) /\
    env0.tables = env3.tables
End

(* Lean: ConLeche.SwapCongr.tableEq  Verify_Extend_Recs.lean:149 *)
Theorem CL_SwapCongr_tableEq:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapCongr env0 env3 ==> (!(TT:CL_Name). CL_Env_findTableQ env0 TT = CL_Env_findTableQ env3 TT)
Proof
  rw [CL_SwapCongr_def, CL_Env_findTableQ_def]
QED

(* Lean: ConLeche.SwapCongr.projEq  Verify_Extend_Recs.lean:157 *)
Theorem CL_SwapCongr_projEq:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapCongr env0 env3 ==>
    (!(sn:CL_Name) (i:num). CL_Env_findProjQ env0 sn i = CL_Env_findProjQ env3 sn i)
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SwapCongr _ _` (assume_tac o MATCH_MP CL_SwapCongr_tableEq) >>
  simp [CL_Env_findProjQ_def]
QED

Theorem CL_swapSh_check_invariant[local]:
  !consts0 consts3 ts (chk:CL_ConstantInfo option -> bool).
    CL_SwapShList consts0 consts3 ==>
    (!cv mI rP isK rules.
       chk (SOME (CL_ConstantInfo_recInfo cv mI rP F [])) =
       chk (SOME (CL_ConstantInfo_recInfo cv mI rP isK rules))) ==>
    !n. chk (CL_Env_findQ <| consts := consts0; tables := ts |> n) =
        chk (CL_Env_findQ <| consts := consts3; tables := ts |> n)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  qpat_x_assum `CL_SwapShList _ _`
    (qspec_then `n` strip_assume_tac o MATCH_MP (Q.SPEC `ts` CL_swapSh_findQ_corr)) >>
  simp []
QED

(* Lean: ConLeche.SwapShList.congr  Verify_Extend_Recs.lean:163 *)
Theorem CL_SwapShList_congr:
  !(consts0:CL_ConstantInfo list) (consts3:CL_ConstantInfo list) (ts:CL_ProjTable list).
    CL_SwapShList consts0 consts3 ==>
    CL_SwapCongr <| consts := consts0 ; tables := ts |> <| consts := consts3 ; tables := ts |>
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SwapShList _ _` (fn h =>
    assume_tac (MATCH_MP (Q.SPEC `ts` CL_swapSh_findQ_corr) h) >>
    assume_tac (MATCH_MP (Q.SPECL [`consts0`, `consts3`, `ts`] CL_swapSh_check_invariant) h)) >>
  `!n. IS_SOME (CL_Env_findQ <|consts := consts0; tables := ts|> n) =
       IS_SOME (CL_Env_findQ <|consts := consts3; tables := ts|> n)` by
    (qpat_x_assum `!(chk:CL_ConstantInfo option -> bool). _` (qspec_then `IS_SOME` mp_tac) >> simp []) >>
  `CL_natLitSupported <|consts := consts0; tables := ts|> =
   CL_natLitSupported <|consts := consts3; tables := ts|>` by
    (qpat_x_assum `!(chk:CL_ConstantInfo option -> bool). _` (fn h =>
       MAP_EVERY (fn chk => mp_tac (Q.SPEC chk h))
         [`CL_natIndOk`, `CL_natZeroOk`, `CL_natSuccOk`]) >>
     simp [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def] >>
     rw [CL_natLitSupported_def]) >>
  simp [CL_SwapCongr_def] >> rpt conj_tac
  >- (gen_tac >>
      qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >>
      simp [CL_ConstantInfo_toConstantVal_def])
  >- (qpat_x_assum `!(chk:CL_ConstantInfo option -> bool). _` (fn h =>
        MAP_EVERY (fn chk => mp_tac (Q.SPEC chk h))
          [`CL_stringTyOk`, `CL_stringOfListTyOk`, `CL_listTyOk`,
           `CL_listNilTyOk`, `CL_listConsTyOk`, `CL_charTyOk`, `CL_charOfNatTyOk`]) >>
      simp [CL_stringTyOk_def, CL_stringOfListTyOk_def, CL_listTyOk_def,
            CL_listNilTyOk_def, CL_listConsTyOk_def, CL_charTyOk_def,
            CL_charOfNatTyOk_def, CL_ConstantInfo_toConstantVal_def] >>
      rw [CL_strLitSupported_def])
  >- (`!n. (case CL_Env_findQ <|consts := consts0; tables := ts|> n of
                NONE => F
              | SOME ci => NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
                           (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []) =
            (case CL_Env_findQ <|consts := consts3; tables := ts|> n of
                NONE => F
              | SOME ci => NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
                           (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName [])` by
        (gen_tac >>
         qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >>
         simp [CL_ConstantInfo_toConstantVal_def]) >>
      simp [CL_natOpGuard_def])
  >- (rpt strip_tac >>
      qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >>
      fs [] >> metis_tac [])
  >- (rpt strip_tac >>
      qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >>
      fs [] >> metis_tac [])
QED

(* Lean: ConLeche.SwapShList.congrEnv  Verify_Extend_Recs.lean:233 *)
Theorem CL_SwapShList_congrEnv:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapShList env0.consts env3.consts ==> env3.tables = env0.tables ==> CL_SwapCongr env0 env3
Proof
  Cases_on `env0` >> Cases_on `env3` >> simp [] >>
  `!cs ts. CL_Env cs ts = <|consts := cs; tables := ts|>` by
    simp [CL_Env_component_equality] >>
  asm_rewrite_tac [] >> metis_tac [CL_SwapShList_congr]
QED

(* Lean: ConLeche.swapSh_find?_corrEnv  Verify_Extend_Recs.lean:243 *)
Theorem CL_swapSh_findQ_corrEnv:
  !(env0:CL_Env) (env3:CL_Env).
    CL_SwapShList env0.consts env3.consts ==>
    (!(n:CL_Name).
       CL_Env_findQ env3 n = CL_Env_findQ env0 n \/
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env0 n = SOME (CL_ConstantInfo_recInfo cv mI rP F []) /\
          CL_Env_findQ env3 n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
          cv.name = n))
Proof
  Cases_on `env0` >> Cases_on `env3` >>
  simp [CL_Env_findQ_def] >>
  mp_tac (Q.SPEC `[]` CL_swapSh_findQ_corr) >>
  simp [CL_Env_findQ_def]
QED
