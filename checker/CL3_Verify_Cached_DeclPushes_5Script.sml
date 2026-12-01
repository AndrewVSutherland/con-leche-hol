Theory CL3_Verify_Cached_DeclPushes_5
Ancestors
  CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_FEnv
  CLT_Kernel_Env CLT_Kernel_Name CLT3_Kernel_Error CLT3_Cached_ParsedC CLT3_Kernel_Env CLT3_Kernel_Name
  CLT3_Kernel_Basis CLT3_Kernel_DeclCheck CLT3_Cached_StateC CLT3_Cached_CheckerC
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockTail
  CLT3_Kernel_CheckerBase CL_Kernel_Name_1 CLT3_Kernel_TrustAxioms CLT3_Cached_IotaReadC
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Expr CLT3_Cached_IndPass CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms
  CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT3_Kernel_Checker CLT3_Cached_Justify CLT3_Kernel_Expr
  CLT3_Cached_Decls CL3_Kernel_Install_1 CL3_Kernel_FEnv_1 CL3_Verify_Cached_WalkersC_1 CL3_Cached_Decls_1
  CL3_Cached_Decls_2 CL3_Cached_Decls_3 CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2
  CL3_Verify_Cached_DeclPushes_3 CL3_Verify_Cached_DeclPushes_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fenv_eq_of_parts:
  CL_FEnv_ok fe1 ==> CL_FEnv_ok fe2 ==>
  fe1.env = fe2.env ==> fe1.idx = fe2.idx ==> fe1.base = fe2.base ==>
  fe1.ovl = fe2.ovl ==> fe1.tbls = fe2.tbls ==> fe1 = fe2
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_component_equality] >> metis_tac []
QED

(* Lean: ConLeche.Cached.pushDelta_mkFEnv  Verify_Cached_DeclPushes.lean:599 *)
Theorem CL_Cached_pushDelta_mkFEnv:
  !(L:CL_ConstantInfo list) (Q:CL_ProjTable list) (env:CL_Env).
    CL_FEnv_pushDelta L Q (CL_mkFEnv env) = CL_mkFEnv (CL_Env_pushDelta env L Q)
Proof
  sg `!ci env. CL_FEnv_push (CL_mkFEnv env) ci =
      CL_mkFEnv (env with consts := ci :: env.consts)`
  >- (rpt gen_tac >> irule fenv_eq_of_parts >>
      simp [CL_FEnv_ok_push, CL_FEnv_ok_mkFEnv] >>
      simp [CL_mkFEnv_def, CL_FEnv_push_def, CL_FEnv_ofParts_def, CL_mkIdxGo_def,
            CL_Env_component_equality]) >>
  sg `!L env. CL_FEnv_pushAll L (CL_mkFEnv env) =
      CL_mkFEnv (env with consts := REVERSE L ++ env.consts)`
  >- (Induct >> simp [CL_FEnv_pushAll_def, REVERSE_DEF, SNOC_APPEND] >>
      ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
      rpt gen_tac >> AP_TERM_TAC >> simp [CL_Env_component_equality]) >>
  sg `!t env. CL_FEnv_pushTable (CL_mkFEnv env) t =
      CL_mkFEnv (env with tables := t :: env.tables)`
  >- (simp [CL_mkFEnv_def, CL_FEnv_pushTable_def, CL_FEnv_ofParts_def,
            CL_mkTblsGo_def, CL_FEnv_component_equality, CL_Env_component_equality]) >>
  sg `!Q env. CL_FEnv_pushTables Q (CL_mkFEnv env) =
      CL_mkFEnv (env with tables := REVERSE Q ++ env.tables)`
  >- (Induct >> simp [CL_FEnv_pushTables_def, REVERSE_DEF, SNOC_APPEND] >>
      ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
      rpt gen_tac >> AP_TERM_TAC >> simp [CL_Env_component_equality]) >>
  simp [CL_FEnv_pushDelta_def, CL_Env_pushDelta_def] >>
  rpt gen_tac >> AP_TERM_TAC >> simp [CL_Env_component_equality]
QED

Theorem checkQuotRecordC_pushes_any:
  !(fe:CL_FEnv).
    !(k:CL_QuotKind) (cv:CL_ConstantVal).
       CL_Cached_Yields (CL_Cached_checkQuotRecordC fe k cv)
         (\(x:CL_FEnv). x = CL_FEnv_push fe (CL_quotAt k cv))
Proof
  rw [CL_Cached_checkQuotRecordC_def, CL_installBasisDeclF_def] >>
  rw [CL_Cached_Yields_def, CL_StateT_bind_ok, CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  fs []
QED

(* Lean: ConLeche.Cached.checkQuotRecordC_pushes  Verify_Cached_DeclPushes.lean:626 *)
Theorem CL_Cached_checkQuotRecordC_pushes:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(k:CL_QuotKind) (cv:CL_ConstantVal).
       CL_Cached_Yields (CL_Cached_checkQuotRecordC fe k cv)
         (\(x:CL_FEnv). x = CL_FEnv_push fe (CL_quotAt k cv)))
Proof
  simp [checkQuotRecordC_pushes_any]
QED

Theorem checkBlockKS_pushes_any:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    !(block:CL_ConstantInfo list) (p:CL_BlockShape).
       CL_Cached_Yields (CL_Cached_checkBlockKS mode fe block p)
         (\(x:CL_FEnv).
            x = CL_FEnv_pushDelta (CL_blockConstants p) (CL_Option_getD (CL_blockTables p p.members) []) fe)
Proof
  rw [CL_Cached_checkBlockKS_def, CL_Cached_blockTablesC_eq,
      CL_Cached_blockConstantsC_eq, CL_StateT_bind_throw] >>
  Cases_on `CL_blockTables p p.members` >>
  simp [CL_unwrapOr_def, CL_Option_getD_def, CL_StateT_bind_throw, CL_StateT_bind_pure] >>
  REPEAT (IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrow]) >>
  simp [CL_Cached_Yields_def, CL_StateT_bind_ok, CL_StateT_throw_apply,
        CL_StateT_pure_apply] >> metis_tac []
QED

(* Lean: ConLeche.Cached.checkBlockKS_pushes  Verify_Cached_DeclPushes.lean:632 *)
Theorem CL_Cached_checkBlockKS_pushes:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(block:CL_ConstantInfo list) (p:CL_BlockShape).
       CL_Cached_Yields (CL_Cached_checkBlockKS mode fe block p)
         (\(x:CL_FEnv).
            x = CL_FEnv_pushDelta (CL_blockConstants p) (CL_Option_getD (CL_blockTables p p.members) []) fe))
Proof
  simp [checkBlockKS_pushes_any]
QED

Theorem yields_bind_eq:
  CL_Cached_Yields m (\x. x = a) /\ CL_Cached_Yields (f a) P ==>
  CL_Cached_Yields (CL_StateT_bind m f) P
Proof
  strip_tac >> irule CL_Cached_Yields_bind' >> qexists_tac `\x. x = a` >> simp []
QED

(* The result constructors of the value checks do not depend on the flags. *)
Theorem decl_value_shapes:
  (!mode fe c v h. CL_Cached_Yields (CL_Cached_checkDefnValCI mode fe c v h)
    (\ci. ci = CL_ConstantInfo_defnInfo c v h)) /\
  (!mode fe c v. CL_Cached_Yields (CL_Cached_checkThmValCI mode fe c v)
    (\ci. ci = CL_ConstantInfo_thmInfo c)) /\
  (!mode fe c v. CL_Cached_Yields (CL_Cached_checkOpaqueValCI mode fe c v)
    (\ci. ci = CL_ConstantInfo_axiomInfo c))
Proof
  simp [CL_Cached_checkDefnValCI_def, CL_Cached_checkThmValCI_def,
        CL_Cached_checkOpaqueValCI_def, CL_StateT_bind_throw] >>
  rpt strip_tac >>
  REPEAT (FIRST [gen_tac, IF_CASES_TAC, irule CL_Cached_Yields_bind >> simp []] >>
          simp [CL_Cached_Yields_ofThrow, CL_Cached_Yields_pure])
QED

Theorem sorry_not_std:
  c.name = CL_sorryAxName ==> ~CL_stdAxiomOkF fe c
Proof
  strip_tac >> imp_res_tac CL_Cached_tolerated_ne_std >>
  fs [CL_stdAxiomOkF_def]
QED

Theorem checkDeclKindC_pushes_any:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    !(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclKindC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe)
Proof
  rpt gen_tac >>
  namedCases_on `pd` ["c", "c v h", "c v", "c v", "block nP", "k c"] >>
  simp [CL_Cached_checkDeclKindC_def, CL_declConstants_def, CL_declTables_def,
        CL_FEnv_pushDelta_def, CL_FEnv_pushTables_def, CL_FEnv_pushAll_def,
        checkQuotRecordC_pushes_any] 
  >~ [`CL_Cached_checkDefnValCI`]
  >- (irule CL_Cached_Yields_bind >> gen_tac >> simp [] >> irule yields_bind_eq >>
      qexists_tac `CL_ConstantInfo_defnInfo c v h` >>
      simp [decl_value_shapes] >>
      REPEAT (FIRST [IF_CASES_TAC, BasicProvers.TOP_CASE_TAC,
                     irule CL_Cached_Yields_bind >> gen_tac >> simp []] >>
              simp [CL_Cached_Yields_ofThrowBind, CL_Cached_Yields_pure]))
  >~ [`CL_Cached_checkThmValCI`]
  >- (irule CL_Cached_Yields_bind >> gen_tac >> simp [] >> irule yields_bind_eq >>
      qexists_tac `CL_ConstantInfo_thmInfo c` >>
      simp [decl_value_shapes, CL_Cached_Yields_pure])
  >~ [`CL_Cached_checkOpaqueValCI`]
  >- (irule CL_Cached_Yields_bind >> gen_tac >> simp [] >> irule yields_bind_eq >>
      qexists_tac `CL_ConstantInfo_axiomInfo c` >>
      simp [decl_value_shapes] >>
      IF_CASES_TAC >> simp [CL_Cached_Yields_pure] >>
      irule CL_Cached_Yields_bind >> simp [CL_Cached_Yields_pure])
  >~ [`CL_Cached_checkIndDeclC`]
  >- (simp [CL_Cached_checkIndDeclC_def] >> IF_CASES_TAC >>
      simp [CL_Cached_Yields_ofThrow] >> namedCases_on `CL_readBlock nP block` ["err", "bp"] >>
      simp [CL_Cached_Yields_ofThrow] >> irule yields_bind_eq >>
      qexists_tac `CL_FEnv_pushDelta (CL_blockConstants bp)
          (CL_Option_getD (CL_blockTables bp bp.members) []) fe` >>
      simp [GSYM CL_FEnv_pushDelta_def, checkBlockKS_pushes_any] >>
      BasicProvers.TOP_CASE_TAC >> simp [CL_Cached_Yields_ofThrow, CL_Cached_Yields_pure])
  >> IF_CASES_TAC >> simp [CL_FEnv_pushAll_def, checkQuotRecordC_pushes_any] >>
  irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  Cases_on `c.name = CL_sorryAxName` >>
  fs [CL_FEnv_pushAll_def, sorry_not_std, CL_Cached_tolerated_ne_trust,
      CL_Cached_tolerated_ne_ofReduce, CL_Cached_tolerated_ne_std] >>
  REPEAT (IF_CASES_TAC >> fs [CL_Cached_Yields_ofThrow, CL_Cached_Yields_pure]) >>
  simp [CL_Cached_Yields_pure]
QED

(* Lean: ConLeche.Cached.checkDeclKindC_pushes  Verify_Cached_DeclPushes.lean:641 *)
Theorem CL_Cached_checkDeclKindC_pushes:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclKindC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe))
Proof
  simp [checkDeclKindC_pushes_any]
QED

Theorem checkDeclC_pushes_any:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    !(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe)
Proof
  rw [CL_Cached_checkDeclC_def] >> irule yields_bind_eq >>
  qexists_tac `CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe` >>
  simp [checkDeclKindC_pushes_any] >>
  IF_CASES_TAC >> simp [CL_Cached_Yields_pure, CL_Cached_Yields_ofThrowBind]
QED

(* Lean: ConLeche.Cached.checkDeclC_pushes  Verify_Cached_DeclPushes.lean:701 *)
Theorem CL_Cached_checkDeclC_pushes:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe))
Proof
  simp [checkDeclC_pushes_any]
QED

Theorem checkDeclStepC_pushes_any:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    !(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe)
Proof
  rw [CL_Cached_checkDeclStepC_def] >>
  irule CL_Cached_Yields_bind >> simp [checkDeclC_pushes_any]
QED

(* Lean: ConLeche.Cached.checkDeclStepC_pushes  Verify_Cached_DeclPushes.lean:710 *)
Theorem CL_Cached_checkDeclStepC_pushes:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe))
Proof
  simp [checkDeclStepC_pushes_any]
QED

(* Lean: ConLeche.Cached.justifiable_constants  Verify_Cached_DeclPushes.lean:719 *)
Theorem CL_Cached_justifiable_constants:
  !(pd:CL_Declaration) (cv:CL_ConstantVal).
    CL_Cached_justifiable pd = SOME cv ==>
    CL_declConstants pd = [CL_ConstantInfo_axiomInfo cv] /\ CL_declTables pd = []
Proof
  Cases >> simp [CL_Cached_justifiable_def, CL_declConstants_def, CL_declTables_def] >>
  rw [CL_Cached_builtinAxiomName_def] >> fs []
QED

(* Lean: ConLeche.Cached.checkRecordC_own  Verify_Cached_DeclPushes.lean:735 *)
Theorem CL_Cached_checkRecordC_own:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_justifiable pd = NONE ==>
       CL_Cached_checkRecordC mode pins J fe pd = CL_Cached_checkDeclStepC mode pins fe pd)
Proof
  rpt gen_tac >> Cases_on `J` >> simp [CL_Cached_checkRecordC_def]
QED

Theorem checkRecordC_pushes_any:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (fe:CL_FEnv).
    !(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkRecordC mode pins J fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe)
Proof
  rpt strip_tac >> namedCases_on `J` ["", "sol"] >>
  namedCases_on `CL_Cached_justifiable pd` ["", "cv"] >>
  simp [CL_Cached_checkRecordC_def, checkDeclStepC_pushes_any] >>
  drule CL_Cached_justifiable_constants >>
  disch_then (fn th => simp [th, CL_FEnv_pushDelta_def, CL_FEnv_pushAll_def, CL_FEnv_pushTables_def]) >>
  irule CL_Cached_Yields_bind >> simp [] >>
  Cases_on `CL_Cached_justifyWhy sol fe cv` >>
  simp [CL_Cached_Yields_ofThrowBind] >>
  IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrowBind] >>
  irule CL_Cached_Yields_bind >> simp [CL_Cached_Yields_pure, CL_Cached_Yields_ofThrowBind]
QED

(* Lean: ConLeche.Cached.checkRecordC_pushes  Verify_Cached_DeclPushes.lean:755 *)
Theorem CL_Cached_checkRecordC_pushes:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkRecordC mode pins J fe pd)
         (\(x:CL_FEnv). x = CL_FEnv_pushDelta (CL_declConstants pd) (CL_declTables pd) fe))
Proof
  simp [checkRecordC_pushes_any]
QED

Theorem push_delta_env_any:
  (CL_FEnv_pushDelta L Q fe).env = CL_Env_pushDelta fe.env L Q
Proof
  sg `!L fe. (CL_FEnv_pushAll L fe).env =
      (fe.env with consts := REVERSE L ++ fe.env.consts)`
  >- (Induct >> simp [CL_FEnv_pushAll_def, CL_FEnv_push_def, REVERSE_DEF, SNOC_APPEND,
                     CL_Env_component_equality] >> ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp []) >>
  sg `!Q fe. (CL_FEnv_pushTables Q fe).env =
      (fe.env with tables := REVERSE Q ++ fe.env.tables)`
  >- (Induct >> simp [CL_FEnv_pushTables_def, CL_FEnv_pushTable_def, REVERSE_DEF, SNOC_APPEND,
                     CL_Env_component_equality] >> ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp []) >>
  simp [CL_FEnv_pushDelta_def, CL_Env_pushDelta_def, CL_Env_component_equality]
QED

Theorem decl_step_env:
  CL_Cached_declStep mode pins maxNatSize J p pd = CL_Except_ok q ==>
  (SND q).env = CL_Env_pushDelta (SND p).env (CL_declConstants pd) (CL_declTables pd)
Proof
  simp [CL_Cached_declStep_def] >> IF_CASES_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> gvs [] >>
  qmatch_asmsub_rename_tac `CL_Except_ok res` >>
  PairCases_on `res` >> gvs [] >>
  drule (SIMP_RULE (srw_ss()) [CL_Cached_Yields_def] checkRecordC_pushes_any) >>
  rw [] >> simp [push_delta_env_any]
QED

(* Lean: ConLeche.Cached.declsRun_env  Verify_Cached_DeclPushes.lean:770 *)
Theorem CL_Cached_declsRun_env:
  !(pins:CL_NatOpPinSet list) (maxNatSize:num) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun mode pins maxNatSize J ds p q ==> (SND q).env = CL_streamEnv ds (SND p).env
Proof
  rpt gen_tac >> qid_spec_tac `q` >> qid_spec_tac `p` >> qid_spec_tac `ds` >>
  ho_match_mp_tac CL_Cached_DeclsRun_ind >> simp [CL_streamEnv_def] >>
  rpt strip_tac >> drule decl_step_env >> disch_tac >> fs []
QED
