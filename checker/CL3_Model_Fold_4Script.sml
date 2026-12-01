Theory CL3_Model_Fold_4
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Kernel_Name CLT3_Kernel_Basis CLT3_Kernel_Env CLT3_Kernel_CoreDefs CLT_Kernel_Expr
  CLT3_Kernel_Basis_Names CLT3_Kernel_TrustAxioms CLT3_Kernel_StdAxioms CL_Kernel_Name_1 CLT_Kernel_Basis
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_SetTheory_Core CLT3_Kernel_Install
  CLT3_Kernel_Inductives_BlockInstall CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2
  CL3_Model_Inductives_RunEnv_3 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Semantics_Decl_1 CL3_Kernel_StdAxioms_1 CL3_Semantics_DeclRun_1 CL3_Kernel_TrustAxioms_1
  CL3_Kernel_Install_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_EnvPreds_1
  CL3_Verify_BasisBlock_1 CL3_Verify_BasisBlock_2 CL3_Kernel_Env_1 CL3_Kernel_Env_2
  CL3_Model_Inductives_BlockRunFacts_1 CL3_Model_Inductives_BlockRunFacts_2
  CL3_Semantics_Inductives_DeclBlock_1 CL3_Semantics_Inductives_DeclBlock_2
  CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3
  CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7 CL3_Model_Harvest_8
  CL3_Model_Harvest_9 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Fold_1 CL3_Model_Fold_2 CL3_Model_Fold_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PlainStep.cons  Model_Fold.lean:165 *)
Theorem CL_Model_PlainStep_cons:
  !(env:CL_Env) (c:CL_ConstantInfo).
    ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames ==>
    CL_Model_PlainStep env <| consts := (c :: env.consts) ; tables := env.tables |>
Proof
  rpt strip_tac >> REWRITE_TAC [CL_Model_PlainStep_def] >> qexists_tac `[c]` >>
  simp [CL_Model_nat_names_of_unreserved]
QED

(* Lean: ConLeche.Model.plainStep_quot  Model_Fold.lean:172 *)
Theorem CL_Model_plainStep_quot:
  !(env:CL_Env) (env2:CL_Env) (k:CL_QuotKind) (cv:CL_ConstantVal).
    CL_Semantics_DeclQuotRun env k cv env2 ==> CL_Model_PlainStep env env2
Proof
  rw [CL_Semantics_DeclQuotRun_def] >> REWRITE_TAC [CL_Model_PlainStep_def] >>
  qexists_tac `[CL_quotAt k cv]` >>
  simp [CL_quotAt_def, CL_Verify_atLps_name] >>
  Cases_on `k` >> EVAL_TAC
QED

(* Lean: ConLeche.Model.plainStep_axiom  Model_Fold.lean:180 *)
Theorem CL_Model_plainStep_axiom:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (cv:CL_ConstantVal).
    CL_Semantics_DeclAxiomRun FF env cv env2 ==>
    CL_basisNamesOk (CL_Declaration_axiomDecl cv) ==>
    CL_Model_PlainStep env env2
Proof
  rw [CL_Semantics_DeclAxiomRun_def] >>
  gvs [CL_basisNamesOk_def] >>
  TRY (drule CL_Model_plainStep_quot >> simp []) >>
  TRY (irule CL_Model_PlainStep_cons >>
       simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
       first_assum ACCEPT_TAC) >>
  REWRITE_TAC [CL_Model_PlainStep_def] >> qexists_tac `[]` >> simp []
QED

(* Lean: ConLeche.Model.basisInstallRun_of_push  Model_Fold.lean:195 *)
Theorem CL_Model_basisInstallRun_of_push:
  !(L:CL_ConstantInfo list) (env:CL_Env).
    ALL_DISTINCT (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) L) ==>
    (!(n:CL_Name).
       MEM n (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) L) ==> CL_Env_findQ env n = NONE) ==>
    CL_Semantics_BasisInstallRun env L (CL_Env_pushDelta env L [])
Proof
  Induct_on `L`
  >- simp [CL_Env_pushDelta_def, CL_Semantics_BasisInstallRun_def, CL_Env_component_equality] >>
  gen_tac >> simp_tac bool_ss [MAP, ALL_DISTINCT] >> rpt strip_tac >>
  simp_tac bool_ss [CL_Semantics_BasisInstallRun_def] >> conj_tac
  >- (qpat_x_assum `!n. _` (qspec_then `CL_ConstantInfo_name h` mp_tac) >> simp []) >>
  `CL_Env_pushDelta env (h::L) [] =
   CL_Env_pushDelta <| consts := h::env.consts; tables := env.tables |> L []` by
    (simp_tac bool_ss [CL_Env_pushDelta_def, REVERSE_DEF, GSYM APPEND_ASSOC, APPEND,
                       CL_Env_accessors, APPEND_NIL] >> simp []) >>
  pop_assum SUBST1_TAC >> first_x_assum irule >>
  simp [CL_Env_findQ_cons] >> rw []
  >- metis_tac [] >>
  qpat_x_assum `!n. _` (qspec_then `n:CL_Name` mp_tac) >>
  simp [CL_Env_findQ_def]
QED

(* Lean: ConLeche.Model.basisInstallRun_consts  Model_Fold.lean:212 *)
Theorem CL_Model_basisInstallRun_consts:
  !(L:CL_ConstantInfo list) (env:CL_Env) (env2:CL_Env).
    CL_Semantics_BasisInstallRun env L env2 ==>
    env2.consts = REVERSE L ++ env.consts /\ env2.tables = env.tables
Proof
  Induct_on `L` >> rw [CL_Semantics_BasisInstallRun_def] >>
  first_x_assum drule >> simp_tac bool_ss [CL_Env_accessors, REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
  simp []
QED

(* Lean: ConLeche.Model.storedAt_names  Model_Fold.lean:225 *)
Theorem CL_Model_storedAt_names:
  !(pins:CL_ConstantInfo list) (block:CL_ConstantInfo list).
    LENGTH pins = LENGTH block ==>
    MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x)
      (MAP2
         (\(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
            CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams)
         pins
         block) =
      MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) pins
Proof
  Induct_on `pins` >> Cases_on `block` >>
  simp [CL_Verify_atLps_name]
QED

Theorem fold_basisHit_names:
  !block kind. CL_basisNameHit block = SOME kind ==>
    kind <> CL_BasisKind_quotK /\
    MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_storedAt kind block) =
      MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed kind)
Proof
  rpt gen_tac >> disch_tac >>
  `kind <> CL_BasisKind_quotK /\
   MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind) = MAP (\x. CL_ConstantInfo_name x) block` by
    (fs [CL_basisNameHit_def, FIND_thm] >> BasicProvers.EVERY_CASE_TAC >> gvs []) >>
  simp [CL_BasisKind_storedAt_def] >> irule CL_Model_storedAt_names >>
  `LENGTH (CL_BasisKind_decls kind) = LENGTH block` by
    (qpat_x_assum `MAP _ _ = MAP _ block` (mp_tac o AP_TERM ``LENGTH : CL_Name list -> num``) >>
     simp []) >>
  `LENGTH (CL_BasisKind_installed kind) = LENGTH (CL_BasisKind_decls kind)` by
    (Cases_on `kind` >> EVAL_TAC) >>
  simp []
QED

Theorem fold_find_some:
  !l (n:CL_Name). MEM n (MAP (\x. CL_ConstantInfo_name x) l) ==>
    IS_SOME (FIND (\x. CL_ConstantInfo_name x = n) l)
Proof
  Induct >> simp [FIND_thm] >> rw [] >> gvs []
QED

Theorem fold_basis_nat_members:
  MEM CL_natName (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed CL_BasisKind_natK)) /\
  MEM CL_natZeroName (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed CL_BasisKind_natK)) /\
  MEM CL_natSuccName (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed CL_BasisKind_natK))
Proof
  EVAL_TAC
QED

Theorem fold_basis_other_names:
  !kind n. kind <> CL_BasisKind_natK ==>
    MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed kind)) ==>
    n <> CL_natName /\ n <> CL_natZeroName /\ n <> CL_natSuccName
Proof
  Cases_on `kind` >> simp [] >> gen_tac >>
  (EVAL_TAC >> strip_tac >> gvs [])
QED

(* Lean: ConLeche.Model.natFacts_basis  Model_Fold.lean:237 *)
Theorem CL_Model_natFacts_basis:
  !(env:CL_Env) (env2:CL_Env) (kind:CL_BasisKind) (block:CL_ConstantInfo list).
    CL_Model_NatFacts env ==>
    CL_basisNameHit block = SOME kind ==>
    CL_Semantics_BasisInstallRun env (CL_BasisKind_storedAt kind block) env2 ==>
    CL_Model_NatFacts env2
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule CL_Model_basisInstallRun_consts >> strip_tac >>
  drule fold_basisHit_names >> strip_tac >>
  Cases_on `kind = CL_BasisKind_natK`
  >- (gvs [] >>
      `!n. MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_installed CL_BasisKind_natK)) ==>
           IS_SOME (CL_Env_findQ env2 n)` by
        (rw [CL_Env_findQ_def] >> irule fold_find_some >>
         simp [MAP_REVERSE] >> metis_tac []) >>
      metis_tac [CL_Model_NatFacts_def, fold_basis_nat_members]) >>
  irule CL_Model_NatFacts_append >>
  qexistsl_tac [`env`, `REVERSE (CL_BasisKind_storedAt kind block)`] >> simp [] >>
  rpt gen_tac >> disch_tac >> irule fold_basis_other_names >>
  qexists_tac `kind` >> simp [] >> metis_tac [MEM_MAP]
QED

Theorem fold_ascii_char:
  !m n. m < 128 /\ n < 128 ==>
    (CL_Char_ofNatAux m = CL_Char_ofNatAux n <=> m = n)
Proof
  rpt strip_tac >>
  `!k. k < 128 ==> CL_Char_toNat (CL_Char_ofNatAux k) = k` by
    (rpt strip_tac >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> decide_tac) >>
  eq_tac >> simp [] >> disch_then (mp_tac o AP_TERM ``CL_Char_toNat``) >> simp []
QED

(* Lean: ConLeche.Model.basisInstallRun_of_block  Model_Fold.lean:279 *)
Theorem CL_Model_basisInstallRun_of_block:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (nP:num) (kind:CL_BasisKind) (p:CL_BlockShape).
    CL_basisNameHit block = SOME kind ==>
    CL_pinListOk block (CL_BasisKind_decls kind) ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_Semantics_BlockRun FF env block p env2 ==>
    CL_Semantics_BasisInstallRun env (CL_BasisKind_storedAt kind block) env2
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_all CL_blockInstall_pinned >> strip_tac >>
  drule CL_readBlock_declared >> strip_tac >>
  drule_all CL_Semantics_blockRun_env >> strip_tac >>
  `!n. MEM n (MAP (\c. CL_ConstantInfo_name c) (CL_blockConstants p)) ==>
       CL_Env_findQ env n = NONE` by
    (rpt strip_tac >> drule_all CL_Model_blockRun_fresh >> simp []) >>
  drule fold_basisHit_names >> strip_tac >>
  gvs [CL_Option_getD_def] >>
  irule CL_Model_basisInstallRun_of_push >>
  Cases_on `kind` >> gvs [] >> EVAL_TAC >> simp [fold_ascii_char]
QED

(* Lean: ConLeche.Model.unreserved_of_basisNamesOk  Model_Fold.lean:311 *)
Theorem CL_Model_unreserved_of_basisNamesOk:
  !(block:CL_ConstantInfo list) (nP:num).
    CL_basisNamesOk (CL_Declaration_indDecl block nP) ==>
    CL_basisNameHit block = NONE ==>
    (!(c:CL_ConstantInfo). MEM c block ==> ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames)
Proof
  rw [CL_basisNamesOk_def] >> fs [EVERY_MEM]
QED

(* Lean: ConLeche.Model.DeclProofLeaf  Model_Fold.lean:320 *)
Definition CL_Model_DeclProofLeaf_def:
  (CL_Model_DeclProofLeaf : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_Declaration -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool)
    (L:'V CL_SetTheory_ops)
    (acval0:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (d:CL_Declaration)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    !(ci:CL_ConstantInfo).
      MEM ci (CL_declConstants d) ==>
      CL_ConstantInfo_isStmtKind ci ==>
      (?(cv:CL_ConstantVal). ci = CL_ConstantInfo_thmInfo cv) \/
      CL_Model_SemPropType L acval0 env (CL_ConstantInfo_toConstantVal ci).type ==>
      acval (CL_ConstantInfo_toConstantVal ci).name = (\(x:CL_Name -> num). CL_Term_Term_prf)
End

Theorem fold_blockRecs_notStmt:
  !rs p c. MEM c (CL_blockRecs p rs) ==> ~CL_ConstantInfo_isStmtKind c
Proof
  Induct_on `rs` >> simp [CL_blockRecs_def] >> rw [] >>
  simp [CL_ConstantInfo_isStmtKind_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.stmtKind_of_ind  Model_Fold.lean:329 *)
Theorem CL_Model_stmtKind_of_ind:
  !(block:CL_ConstantInfo list) (nP:num) (ci:CL_ConstantInfo).
    MEM ci (CL_declConstants (CL_Declaration_indDecl block nP)) ==> ~CL_ConstantInfo_isStmtKind ci
Proof
  rpt gen_tac >> simp [CL_declConstants_def] >> BasicProvers.TOP_CASE_TAC >>
  rw [CL_blockConstants_def, CL_blockFormers_def, CL_blockCtors_def,
      MEM_FLAT, MEM_MAP, FORALL_PROD, EXISTS_PROD] >>
  gvs [MEM_MAP, CL_ConstantInfo_isStmtKind_def] >> metis_tac [fold_blockRecs_notStmt]
QED
