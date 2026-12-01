Theory CL3_Verify_Cached_PushChain_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_DeclCheck
  CLT3_Cached_StateC CLT3_Cached_ParsedC CLT3_Kernel_Env CLT3_Kernel_Basis CLT3_Kernel_TrustAxioms
  CLT_Kernel_CoreDefs CLT3_Cached_IotaReadC CLT3_Cached_CheckerC CLT3_Kernel_NatOpPinSet CLT_Kernel_Expr
  CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndPass CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms
  CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT3_Kernel_Checker CLT3_Cached_Justify CLT3_Kernel_Expr
  CLT3_Cached_Decls CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2
  CL3_Verify_Cached_DeclPushes_3 CL3_Verify_Cached_DeclPushes_4 CL3_Verify_Cached_DeclPushes_5
  CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Cached_Decls_1 CL3_Cached_Decls_2 CL3_Cached_Decls_3
  CL3_Verify_Cached_PushChain_1 CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3
  CL3_Verify_Cached_PushChain_4 CL3_Verify_Cached_PushChain_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.installBasisDeclF_push  Verify_Cached_PushChain.lean:527 *)
Theorem CL_Cached_installBasisDeclF_push:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(ci:CL_ConstantInfo).
       CL_Cached_Yields (CL_installBasisDeclF fe ci) (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt strip_tac >> simp [CL_installBasisDeclF_def] >> IF_CASES_TAC >>
  simp [CL_Cached_Yields_ofThrowBind] >> irule CL_Cached_Yields_pure >>
  metis_tac [CL_Cached_PushChain_push, IS_NONE_EQ_NONE]
QED

(* Lean: ConLeche.Cached.checkQuotRecordC_push  Verify_Cached_PushChain.lean:535 *)
Theorem CL_Cached_checkQuotRecordC_push:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(k:CL_QuotKind) (cv:CL_ConstantVal).
       CL_Cached_Yields (CL_Cached_checkQuotRecordC fe k cv) (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt strip_tac >> simp [CL_Cached_checkQuotRecordC_def] >>
  rpt IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrowBind] >>
  metis_tac [CL_Cached_installBasisDeclF_push]
QED

Theorem pc_yields_pure:
  CL_Cached_Yields (CL_StateT_pure a) P <=> P a
Proof
  simp [CL_Cached_Yields_def, CL_StateT_pure_apply]
QED

val pc_basic_simps = [CL_Cached_Yields_ofThrow, CL_Cached_Yields_ofThrowBind,
                     pc_yields_pure];

fun pc_ybind_shape q th =
  irule CL_Cached_Yields_bind' >> qexists_tac q >>
  conj_tac >> TRY (irule th >> simp [] >> NO_TAC) >>
  rpt strip_tac >> gvs [];

val pc_fresh_bind =
  pc_ybind_shape `\(x:unit). CL_FEnv_findQ fe (cv:CL_ConstantVal).name = NONE`
                 CL_Cached_checkConstantValC_fresh;

val pc_finish =
  rpt (CHANGED_TAC (simp pc_basic_simps) ORELSE
       irule CL_Cached_Yields_bind ORELSE gen_tac ORELSE
       BasicProvers.CASE_TAC ORELSE IF_CASES_TAC) >>
  fs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_Cached_PushChain_push, CL_ConstantInfo_name_def,
             CL_ConstantInfo_toConstantVal_def];

(* Lean: ConLeche.Cached.checkDeclKindC_push  Verify_Cached_PushChain.lean:543 *)
Theorem CL_Cached_checkDeclKindC_push:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclKindC mode pins fe pd)
         (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  namedCases_on `pd` ["cv", "cv value hint", "cv value", "cv value", "block nP", "k cv"] >>
  simp [CL_Cached_checkDeclKindC_def]
  >- (IF_CASES_TAC >- metis_tac [CL_Cached_checkQuotRecordC_push] >>
      pc_fresh_bind >> pc_finish)
  >- (pc_fresh_bind >>
      pc_ybind_shape `\ci. ci = CL_ConstantInfo_defnInfo cv value hint`
                     CL_Cached_checkDefnValCI_shape >> pc_finish)
  >- (pc_fresh_bind >>
      pc_ybind_shape `\ci. ci = CL_ConstantInfo_thmInfo cv`
                     CL_Cached_checkThmValCI_shape >> pc_finish)
  >- (pc_fresh_bind >>
      pc_ybind_shape `\ci. ci = CL_ConstantInfo_axiomInfo cv`
                     CL_Cached_checkOpaqueValCI_shape >> pc_finish)
  >- (simp [CL_Cached_checkIndDeclC_def] >> Cases_on `CL_indParamsOk nP block` >>
      simp [CL_Cached_Yields_ofThrow] >> Cases_on `CL_readBlock nP block` >>
      simp [CL_Cached_Yields_ofThrow] >>
      irule CL_Cached_Yields_bind' >>
      qexists_tac `\fe'. CL_Cached_PushChain env fe'` >>
      conj_tac
      >- (rpt strip_tac >> gvs [] >> BasicProvers.CASE_TAC >> simp pc_basic_simps >> fs []) >>
      irule CL_Cached_checkBlockKS_push >> metis_tac [CL_readBlock_declared]) >>
  metis_tac [CL_Cached_checkQuotRecordC_push]
QED

(* Lean: ConLeche.Cached.checkDeclC_push  Verify_Cached_PushChain.lean:599 *)
Theorem CL_Cached_checkDeclC_push:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclC mode pins fe pd) (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt strip_tac >> simp [CL_Cached_checkDeclC_def] >>
  irule CL_Cached_Yields_bind' >>
  qexists_tac `\fe'. CL_Cached_PushChain env fe'` >>
  conj_tac >> TRY (irule CL_Cached_checkDeclKindC_push >> simp [] >> NO_TAC) >>
  rpt strip_tac >> gvs [] >> IF_CASES_TAC >> simp pc_basic_simps >> fs []
QED

(* Lean: ConLeche.Cached.checkDeclStepC_push  Verify_Cached_PushChain.lean:607 *)
Theorem CL_Cached_checkDeclStepC_push:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe pd)
         (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt strip_tac >> simp [CL_Cached_checkDeclStepC_def] >>
  irule CL_Cached_Yields_bind >> metis_tac [CL_Cached_checkDeclC_push]
QED

(* Lean: ConLeche.Cached.checkRecordC_push  Verify_Cached_PushChain.lean:614 *)
Theorem CL_Cached_checkRecordC_push:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(pd:CL_Declaration).
       CL_Cached_Yields (CL_Cached_checkRecordC mode pins J fe pd)
         (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt strip_tac >> namedCases_on `J` ["", "sol"] >>
  simp [CL_Cached_checkRecordC_def] >>
  TRY (irule CL_Cached_checkDeclStepC_push >> simp [] >> NO_TAC) >>
  namedCases_on `CL_Cached_justifiable pd` ["", "cv"] >>
  simp [] >>
  TRY (irule CL_Cached_checkDeclStepC_push >> simp [] >> NO_TAC) >>
  irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  Cases_on `CL_Cached_justifyWhy sol fe cv` >> simp pc_basic_simps >>
  pc_fresh_bind >> pc_finish
QED

Theorem pc_chain_ok:
  CL_Cached_PushChain env fe ==> CL_FEnv_ok fe
Proof
  simp [CL_Cached_PushChain_def] >> strip_tac >>
  qpat_x_assum `fe = _` (ONCE_REWRITE_TAC o single) >>
  simp [CL_FEnv_ok_mkFEnv]
QED

(* Lean: ConLeche.Cached.declsRun_chain  Verify_Cached_PushChain.lean:629 *)
Theorem CL_Cached_declsRun_chain:
  !(pins:CL_NatOpPinSet list) (maxNatSize:num) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (env:CL_Env) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun mode pins maxNatSize J ds p q ==>
    CL_Cached_PushChain env (SND p) ==>
    CL_Cached_PushChain env (SND q)
Proof
  rpt gen_tac >> qid_spec_tac `q` >> qid_spec_tac `p` >> qid_spec_tac `ds` >>
  ho_match_mp_tac CL_Cached_DeclsRun_ind >> rpt strip_tac >>
  first_x_assum irule >>
  drule CL_Cached_declStep_ok >> strip_tac >> gvs [] >>
  metis_tac [pc_chain_ok, CL_Cached_checkRecordC_push, CL_Cached_Yields_def]
QED
