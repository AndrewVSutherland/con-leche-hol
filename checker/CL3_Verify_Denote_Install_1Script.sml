Theory CL3_Verify_Denote_Install_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Basis_Names CL_Kernel_Expr_2
  CL3_Kernel_CoreDefs_1 CL3_Verify_EnvGuards_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_EnvPreds_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natLitSupported_cons  Verify_Denote_Install.lean:53 *)
Theorem CL_Verify_natLitSupported_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_natLitSupported env ==>
    CL_natLitSupported <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rw [CL_natLitSupported_def] >>
  imp_res_tac (Q.prove
    (`!x. (CL_natIndOk x ==> IS_SOME x) /\
           (CL_natZeroOk x ==> IS_SOME x) /\
           (CL_natSuccOk x ==> IS_SOME x)`,
     Cases >> simp [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def])) >>
  simp [CL_Env_findQ_cons_of_isSome]
QED
(* Lean: ConLeche.Verify.strLitSupported_cons  Verify_Denote_Install.lean:69 *)
Theorem CL_Verify_strLitSupported_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_strLitSupported env ==>
    CL_strLitSupported <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rw [CL_strLitSupported_def] >>
  imp_res_tac (Q.prove
    (`!x. (CL_stringTyOk x ==> IS_SOME x) /\
           (CL_stringOfListTyOk x ==> IS_SOME x) /\
           (CL_listTyOk x ==> IS_SOME x) /\
           (CL_listNilTyOk x ==> IS_SOME x) /\
           (CL_listConsTyOk x ==> IS_SOME x) /\
           (CL_charTyOk x ==> IS_SOME x) /\
           (CL_charOfNatTyOk x ==> IS_SOME x)`,
     Cases >> simp [CL_stringTyOk_def, CL_stringOfListTyOk_def, CL_listTyOk_def, CL_listNilTyOk_def, CL_listConsTyOk_def, CL_charTyOk_def, CL_charOfNatTyOk_def])) >>
  simp [CL_Env_findQ_cons_of_isSome, CL_Verify_natLitSupported_cons]
QED
(* Lean: ConLeche.Verify.natOpGuard_cons  Verify_Denote_Install.lean:95 *)
Theorem CL_Verify_natOpGuard_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo) (c:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_natOpGuard env c ==>
    CL_natOpGuard <| consts := (c0 :: env.consts) ; tables := env.tables |> c
Proof
  rpt gen_tac >> disch_tac >> simp [CL_natOpGuard_def, EVERY_MEM] >>
  strip_tac >> rpt conj_tac
  >- metis_tac [CL_Verify_natLitSupported_cons]
  >- metis_tac [CL_Env_findQ_cons_of_isSome]
  >- (rpt strip_tac >> fs [] >>
      `IS_SOME (CL_Env_findQ env CL_boolTrueName)` by
        (Cases_on `CL_Env_findQ env CL_boolTrueName` >> fs []) >>
      `IS_SOME (CL_Env_findQ env CL_boolFalseName)` by
        (Cases_on `CL_Env_findQ env CL_boolFalseName` >> fs []) >>
      simp [CL_Env_findQ_cons_of_isSome])
QED
(* Lean: ConLeche.Verify.natOpCod_of_find  Verify_Denote_Install.lean:124 *)
Theorem CL_Verify_natOpCod_of_find:
  !(env:CL_Env) (env':CL_Env) (c:CL_Name) (e:CL_Expr).
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env CL_boolName = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ env' CL_boolName = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci)) ==>
    CL_natOpCod env c e ==>
    CL_natOpCod env' c e
Proof
  rw [CL_natOpCod_def] >>
  Cases_on `CL_Env_findQ env CL_boolName` >> fs [] >>
  first_x_assum drule >> strip_tac >> simp []
QED
(* Lean: ConLeche.Verify.natOpTyPinned_of_find  Verify_Denote_Install.lean:146 *)
Theorem CL_Verify_natOpTyPinned_of_find:
  !(env:CL_Env) (env':CL_Env) (c:CL_Name) (ty:CL_Expr).
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env CL_boolName = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ env' CL_boolName = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci)) ==>
    CL_natOpTyPinned env c ty ==>
    CL_natOpTyPinned env' c ty
Proof
  rw [CL_natOpTyPinned_def] >> rpt (CASE_TAC >> fs []) >> fs [] >>
  metis_tac [CL_Verify_natOpCod_of_find]
QED
(* Lean: ConLeche.Verify.natOpPinnedOk_of_find  Verify_Denote_Install.lean:167 *)
Theorem CL_Verify_natOpPinnedOk_of_find:
  !(env:CL_Env) (env':CL_Env) (n:CL_Name).
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env CL_boolName = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ env' CL_boolName = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci)) ==>
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ env' n = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci)) ==>
    CL_natOpPinnedOk env n ==>
    CL_natOpPinnedOk env' n
Proof
  rpt strip_tac >> imp_res_tac CL_natOpPinnedOk_inv >>
  metis_tac [CL_natOpPinnedOk_of, CL_Verify_natOpTyPinned_of_find]
QED
(* Lean: ConLeche.Verify.natOpDepsOk_of_find  Verify_Denote_Install.lean:180 *)
Theorem CL_Verify_natOpDepsOk_of_find:
  !(env:CL_Env) (env':CL_Env) (c:CL_Name).
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env CL_boolName = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ env' CL_boolName = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci)) ==>
    (!(n:CL_Name).
       MEM n (CL_natOpDeps c) ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (?(ci':CL_ConstantInfo).
             CL_Env_findQ env' n = SOME ci' /\
             CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci))) ==>
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    EVERY (CL_natOpPinnedOk env') (CL_natOpDeps c)
Proof
  simp [EVERY_MEM] >> metis_tac [CL_Verify_natOpPinnedOk_of_find]
QED
(* Lean: ConLeche.Verify.find?_cons_keep  Verify_Denote_Install.lean:192 *)
Theorem CL_Verify_findQ_cons_keep:
  !(env:CL_Env) (c0:CL_ConstantInfo) (n:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    (!(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       (?(ci':CL_ConstantInfo).
          CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |> n = SOME ci' /\
          CL_ConstantInfo_toConstantVal ci' = CL_ConstantInfo_toConstantVal ci))
Proof
  rpt strip_tac >> qexists_tac `ci` >>
  `IS_SOME (CL_Env_findQ env n)` by simp [] >>
  metis_tac [CL_Env_findQ_cons_of_isSome]
QED
(* Lean: ConLeche.Verify.natOpPinnedOk_cons  Verify_Denote_Install.lean:200 *)
Theorem CL_Verify_natOpPinnedOk_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo) (n:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_natOpPinnedOk env n ==>
    CL_natOpPinnedOk <| consts := (c0 :: env.consts) ; tables := env.tables |> n
Proof
  rpt strip_tac >>
  irule (Q.SPECL [`env`, `<| consts := c0 :: env.consts; tables := env.tables |>`, `n`]
    CL_Verify_natOpPinnedOk_of_find) >>
  simp [CL_Verify_findQ_cons_keep]
QED
(* Lean: ConLeche.Verify.natOpDepsOk_cons  Verify_Denote_Install.lean:206 *)
Theorem CL_Verify_natOpDepsOk_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo) (c:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
    EVERY (CL_natOpPinnedOk <| consts := (c0 :: env.consts) ; tables := env.tables |>) (CL_natOpDeps c)
Proof
  simp [EVERY_MEM] >> metis_tac [CL_Verify_natOpPinnedOk_cons]
QED
(* Lean: ConLeche.Verify.ProjOkT.cons  Verify_Denote_Install.lean:218 *)
Theorem CL_Verify_ProjOkT_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_ProjOkT env ==>
    CL_EnvWF env ==>
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_ProjOkT <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rw [CL_ProjOkT_def] >>
  irule CL_TableHead_mono >> qexists_tac `env` >> conj_tac
  >- (rpt strip_tac >>
      `IS_SOME (CL_Env_findQ env n)` by simp [] >>
      metis_tac [CL_Env_findQ_cons_of_isSome])
  >- (drule_then (qspec_then `c0` mp_tac) CL_EnvWF_findTableQ_cons >>
      simp [] >> metis_tac [])
QED
(* Lean: ConLeche.Verify.ProjOkT.pushTable  Verify_Denote_Install.lean:233 *)
Theorem CL_Verify_ProjOkT_pushTable:
  !(env:CL_Env) (t:CL_ProjTable).
    CL_ProjOkT env ==>
    CL_TableHead env t ==>
    CL_ProjOkT <| consts := env.consts ; tables := (t :: env.tables) |>
Proof
  rw [CL_ProjOkT_def] >>
  irule CL_TableHead_mono >> qexists_tac `env` >>
  simp [CL_Env_findQ_def] >>
  qpat_x_assum `CL_Env_findTableQ _ _ = SOME _` mp_tac >>
  simp [CL_Env_findTableQ_pushTable] >> rw [] >> metis_tac []
QED
(* Lean: ConLeche.Verify.acvalWith  Verify_Denote_Install.lean:248 *)
Definition CL_Verify_acvalWith_def:
  (CL_Verify_acvalWith : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> ((CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (n:CL_Name)
    (A:(CL_Name -> num) -> CL_Term_Term)
    (c:CL_Name)
    (psi:CL_Name -> num) =
    if c = n then A psi else acval c psi
End
(* Lean: ConLeche.Verify.acvalWith_ne  Verify_Denote_Install.lean:253 *)
Theorem CL_Verify_acvalWith_ne:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (c:CL_Name).
    c <> n ==> CL_Verify_acvalWith acval n A c = acval c
Proof
  simp [FUN_EQ_THM, CL_Verify_acvalWith_def]
QED
(* Lean: ConLeche.Verify.acvalWith_self  Verify_Denote_Install.lean:258 *)
Theorem CL_Verify_acvalWith_self:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_Verify_acvalWith acval n A n = A
Proof
  simp [FUN_EQ_THM, CL_Verify_acvalWith_def]
QED
