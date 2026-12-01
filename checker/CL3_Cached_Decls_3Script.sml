Theory CL3_Cached_Decls_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_Decls CLT3_Cached_Justify CLT3_Cached_StateC
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Cached_Decls_1 CL3_Cached_Decls_2
  CLT3_Cached_ParsedC CLT3_Cached_CheckerC CLT3_Kernel_DeclCheck
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem state_if_ok[local]:
  ((if b then m else n) s = CL_Except_ok r) <=>
  (b /\ m s = CL_Except_ok r) \/ (~b /\ n s = CL_Except_ok r)
Proof
  Cases_on `b` >> simp []
QED

(* Successful actions preserve the erased FEnv proof fields. *)
Theorem checkBlockKS_FEnv_ok[local]:
  CL_FEnv_ok fe /\
  CL_Cached_checkBlockKS mode fe block shape s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe'
Proof
  simp [CL_Cached_checkBlockKS_def, CL_StateT_bind_throw,
        state_if_ok, CL_StateT_throw_apply,
        CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rw [] >> gvs [CL_FEnv_ok_pushDelta]
QED

Theorem checkIndDeclC_FEnv_ok[local]:
  CL_FEnv_ok fe /\
  CL_Cached_checkIndDeclC mode fe block nP s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe'
Proof
  simp [CL_Cached_checkIndDeclC_def] >>
  IF_CASES_TAC >> simp [CL_StateT_throw_apply] >>
  Cases_on `CL_readBlock nP block` >>
  simp [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Except_CASE (CL_Cached_blockReadsOkC _ _) _ _ _ = _` mp_tac >>
  CASE_TAC >> gvs [CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  metis_tac [checkBlockKS_FEnv_ok]
QED

Theorem checkQuotRecordC_FEnv_ok[local]:
  CL_FEnv_ok fe /\
  CL_Cached_checkQuotRecordC fe k cv s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe'
Proof
  simp [CL_Cached_checkQuotRecordC_def, CL_installBasisDeclF_def,
        CL_StateT_bind_throw, state_if_ok,
        CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  rw [] >> gvs [CL_FEnv_ok_push]
QED

Theorem checkDeclKindC_FEnv_ok[local]:
  CL_FEnv_ok fe /\
  CL_Cached_checkDeclKindC mode pins fe pd s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe'
Proof
  Cases_on `pd` >>
  simp [CL_Cached_checkDeclKindC_def, CL_StateT_bind_throw, state_if_ok,
        CL_StateT_throw_apply, CL_StateT_bind_ok,
        CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [CL_FEnv_ok_push] >>
  TRY (drule_all_then ACCEPT_TAC checkQuotRecordC_FEnv_ok) >>
  TRY (drule_all_then ACCEPT_TAC checkIndDeclC_FEnv_ok) >>
  qpat_x_assum `option_CASE (CL_FEnv_findQ _ _) _ _ _ = _` mp_tac >>
  qmatch_goalsub_abbrev_tac `option_CASE lookup _ _ _` >>
  namedCases_on `lookup` ["", "found"] >> gvs [CL_StateT_throw_apply] >>
  Cases_on `found:CL_ConstantInfo` >> gvs [CL_StateT_bind_throw, CL_StateT_throw_apply,
                   state_if_ok, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [CL_FEnv_ok_push]
QED

Theorem checkRecordC_FEnv_ok[local]:
  CL_FEnv_ok fe /\
  CL_Cached_checkRecordC mode pins J fe pd s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe'
Proof
  Cases_on `J` >> Cases_on `CL_Cached_justifiable pd` >>
  simp [CL_Cached_checkRecordC_def, CL_Cached_checkDeclStepC_def,
        CL_Cached_checkDeclC_def, CL_StateT_bind_ok, CL_StateT_bind_throw,
        state_if_ok, CL_StateT_throw_apply,
        CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >>
  TRY (drule_all_then ACCEPT_TAC checkDeclKindC_FEnv_ok) >>
  qpat_x_assum `option_CASE (CL_Cached_justifyWhy _ _ _) _ _ _ = _` mp_tac >>
  qmatch_goalsub_abbrev_tac `option_CASE why _ _ _` >>
  Cases_on `why` >> simp [CL_StateT_bind_throw, state_if_ok, CL_StateT_throw_apply,
                   CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [CL_FEnv_ok_push]
QED

Theorem declStep_FEnv_ok[local]:
  CL_FEnv_ok (SND p) /\
  CL_Cached_declStep mode pins maxNatSize J p pd = CL_Except_ok q ==>
  CL_FEnv_ok (SND q)
Proof
  strip_tac >> drule CL_Cached_declStep_ok >>
  rpt strip_tac >> gvs [] >> drule_all_then ACCEPT_TAC checkRecordC_FEnv_ok
QED

Theorem CL_Cached_foldlM_FEnv_ok:
  !ds mode pins maxNatSize J p q.
    CL_FEnv_ok (SND p) /\
    CL_List_foldlM_exc (CL_Cached_declStep mode pins maxNatSize J) p ds =
      CL_Except_ok q ==>
    CL_FEnv_ok (SND q)
Proof
  Induct_on `ds`
  >- simp [CL_List_foldlM_exc_def]
  >> simp [CL_List_foldlM_exc_def, CL_Except_bind_ok]
  >> rpt strip_tac
  >> metis_tac [declStep_FEnv_ok]
QED

(* Lean: ConLeche.Cached.checkDecls_run  Cached_Decls.lean:157 *)
Theorem CL_Cached_checkDecls_run:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (justify:CL_Env option) (env:CL_Env).
    CL_Cached_checkDeclsWith mode pins maxNatSize ds justify = CL_Except_ok env ==>
    (?(n:num) (fe:CL_FEnv).
       CL_FEnv_ok fe /\
       CL_Cached_DeclsRun mode pins maxNatSize
         (CL_Cached_solutionOf justify (CL_Cached_sideRecords justify ds))
         (CL_Cached_sideRecords justify ds)
         (0, CL_mkFEnv CL_Env_empty)
         (n, fe) /\
       fe.env = env)
Proof
  simp [CL_Cached_checkDeclsWith_def, CL_Except_bind_ok]
  >> rpt strip_tac
  >> PairCases_on `p`
  >> gvs []
  >> qspecl_then [`CL_Cached_sideRecords justify ds`, `mode`, `pins`,
                  `maxNatSize`, `CL_Cached_solutionOf justify (CL_Cached_sideRecords justify ds)`,
                  `(0, CL_mkFEnv CL_Env_empty)`, `(p0,p1)`]
                 mp_tac CL_Cached_foldlM_FEnv_ok
  >> simp [CL_FEnv_ok_mkFEnv]
  >> strip_tac
  >> qexistsl_tac [`p0`, `p1`]
  >> simp []
  >> irule CL_Cached_DeclsRun_of_foldlM
  >> simp []
QED
