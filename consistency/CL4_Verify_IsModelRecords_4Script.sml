Theory CL4_Verify_IsModelRecords_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_EvalLemmas CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_Level CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT3_Kernel_Basis
  CLT3_Kernel_Basis_Names CLT3_Kernel_Basis_False CLT3_Kernel_Canon CLT3_Kernel_Error CLT3_Kernel_FEnv
  CLT3_Kernel_NatOpPinSet CLT3_Cached_ParsedC CLT3_Cached_Justify CLT3_Cached_Decls CLT3_IsModel
  CLT4_IsModelBasis CL_Verify_EnvWF_1 CL3_Kernel_Install_1 CL3_Cached_Decls_1 CL3_Cached_Decls_3
  CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_PushChain_4 CL3_Verify_Driver_Reach_1
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Verify_BasisBlock_1 CL3_Verify_PinRen_1
  CL3_Verify_IsModelRecords_1 CL4_Verify_Cached_DeclPushes_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Continues the port of ConLeche/Verify/IsModelRecords.lean after checker/CL3_Verify_IsModelRecords_3
   (which ends with checkDecls_recordsStored, Lean line 602): the section "The pinned blocks an accepted
   stream declares", up to checkDecls_declaresFalse (Lean line 809). *)

(* Lean: ConLeche.Cached.checkDeclStepC_basisNamesOk  Verify_IsModelRecords.lean:615 *)
Theorem CL_Cached_checkDeclStepC_basisNamesOk:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (fe:CL_FEnv) (d:CL_Declaration) (s:CL_Cached_CState) (r:CL_FEnv # CL_Cached_CState).
    CL_Cached_checkDeclStepC mode pins fe d s = CL_Except_ok r ==> CL_basisNamesOk d
Proof
  rpt gen_tac >> PairCases_on `r` >>
  simp [CL_Cached_checkDeclStepC_def, CL_Cached_checkDeclC_def, CL_StateT_bind_ok] >>
  rpt strip_tac >> CCONTR_TAC >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply]
QED

(* Both routes of the record check (its own check, and the justification route) pass the reserved names'
   check: the two cases of the Lean proof of declsRun_basisNamesOk. *)
Theorem record_basisNamesOk[local]:
  !mode pins J fe pd s r.
    CL_Cached_checkRecordC mode pins J fe pd s = CL_Except_ok r ==> CL_basisNamesOk pd
Proof
  rpt gen_tac >> PairCases_on `r` >>
  Cases_on `J` >> Cases_on `CL_Cached_justifiable pd` >> simp [CL_Cached_checkRecordC_def] >>
  TRY (metis_tac [CL_Cached_checkDeclStepC_basisNamesOk]) >>
  simp [CL_StateT_bind_ok] >> rpt strip_tac >> CCONTR_TAC >>
  qpat_x_assum `_ = CL_Except_ok (r0,r1)` mp_tac >> simp [] >>
  CASE_TAC >> simp [CL_StateT_bind_ok, CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.declsRun_basisNamesOk  Verify_IsModelRecords.lean:630 *)
Theorem CL_Cached_declsRun_basisNamesOk:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun mode pins maxNatSize J ds p q ==>
    (!(d:CL_Declaration). MEM d ds ==> CL_basisNamesOk d)
Proof
  ntac 4 gen_tac >> ho_match_mp_tac CL_Cached_DeclsRun_ind >>
  simp [MEM] >> rpt strip_tac >> gvs [] >>
  imp_res_tac CL_Cached_declStep_ok >> gvs [] >>
  metis_tac [record_basisNamesOk]
QED

(* Lean: ConLeche.Cached.pinnedKinds  Verify_IsModelRecords.lean:658 *)
Definition CL_Cached_pinnedKinds_def:
  CL_Cached_pinnedKinds = [CL_BasisKind_eqK; CL_BasisKind_natK; CL_BasisKind_emptyK; CL_BasisKind_falseK]
End

Theorem sideRecord_ind[local]:
  !d block nP.
    CL_Cached_sideRecord d = CL_Declaration_indDecl block nP ==> d = CL_Declaration_indDecl block nP
Proof
  Cases >> rw [CL_Cached_sideRecord_def]
QED

(* Lean: ConLeche.Cached.mem_sideRecords_ind  Verify_IsModelRecords.lean:661 *)
Theorem CL_Cached_mem_sideRecords_ind:
  !(j:CL_Env option) (ds:CL_Declaration list) (block:CL_ConstantInfo list) (nP:num).
    MEM (CL_Declaration_indDecl block nP) (CL_Cached_sideRecords j ds) ==>
    MEM (CL_Declaration_indDecl block nP) ds
Proof
  Cases >> simp [CL_Cached_sideRecords_def, MEM_MAP] >> metis_tac [sideRecord_ind]
QED

(* The closed facts about names that the Lean proof of checkDecls_pinned gets by `decide`. *)
Theorem ascii_char_11[local]:
  !m n. m < 128 /\ n < 128 ==> (CL_Char_ofNatAux m = CL_Char_ofNatAux n <=> m = n)
Proof
  rpt strip_tac >> eq_tac >> simp [] >>
  disch_then (mp_tac o AP_TERM ``CL_Char_toNat``) >> simp [CL_Char_toNat_ofNatAux]
QED

Theorem pinned_names_reserved[local]:
  !kind n.
    MEM kind CL_Cached_pinnedKinds ==>
    MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind)) ==>
    MEM n CL_reservedBasisNames
Proof
  simp [CL_Cached_pinnedKinds_def] >> rpt strip_tac >> gvs [] >>
  pop_assum mp_tac >> EVAL_TAC >> rw [] >> simp []
QED

Theorem pinned_names_unique[local]:
  !kind kind' n.
    MEM kind CL_Cached_pinnedKinds ==>
    MEM kind' CL_Cached_pinnedKinds ==>
    MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind)) ==>
    MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind')) ==>
    kind' = kind
Proof
  simp [CL_Cached_pinnedKinds_def] >> rpt strip_tac >> gvs [] >>
  rpt (pop_assum mp_tac) >> EVAL_TAC >> rw [] >> fs [ascii_char_11]
QED

Theorem pinned_names_not_quot[local]:
  !kind n k.
    MEM kind CL_Cached_pinnedKinds ==>
    MEM n (MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind)) ==>
    CL_ConstantInfo_name (CL_quotPin k) <> n
Proof
  simp [CL_Cached_pinnedKinds_def] >> rpt strip_tac >> gvs [] >> Cases_on `k` >>
  rpt (pop_assum mp_tac) >> EVAL_TAC >> rw [] >> fs [ascii_char_11]
QED

Theorem basisNameHit_some[local]:
  !block kind'.
    CL_basisNameHit block = SOME kind' ==>
    MEM kind' CL_Cached_pinnedKinds /\
    MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls kind') = MAP (\x. CL_ConstantInfo_name x) block
Proof
  rpt gen_tac >> simp [CL_basisNameHit_def, CL_Cached_pinnedKinds_def, FIND_thm] >>
  rpt (COND_CASES_TAC >> simp []) >> rw [] >> fs []
QED

(* Lean: ConLeche.Cached.checkDecls_pinned  Verify_IsModelRecords.lean:680 *)
Theorem CL_Cached_checkDecls_pinned:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (justify:CL_Env option) (env:CL_Env).
    CL_Cached_checkDeclsWith mode pins maxNatSize ds justify = CL_Except_ok env ==>
    (!(kind:CL_BasisKind).
       MEM kind CL_Cached_pinnedKinds ==>
       (!(n:CL_Name).
          MEM n (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) (CL_BasisKind_decls kind)) ==>
          IS_SOME (CL_Env_findQ env n) ==>
          (?(block:CL_ConstantInfo list) (nP:num).
             MEM (CL_Declaration_indDecl block nP) ds /\
             CL_listBeqBy CL_pinCopyOk block (CL_BasisKind_decls kind))))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >> rpt disch_tac >>
  drule CL_Cached_checkDecls_env >> disch_tac >>
  drule CL_Cached_checkDecls_run >> strip_tac >>
  drule CL_Cached_declsRun_basisNamesOk >> disch_tac >>
  Cases_on `CL_Env_findQ env n` >> fs [] >>
  rename1 `CL_Env_findQ env n = SOME ci` >>
  imp_res_tac CL_Env_findQ_name >> imp_res_tac CL_Env_findQ_mem >>
  `?d. MEM d (CL_Cached_sideRecords justify ds) /\ MEM ci (CL_declConstants d)` by
     (qpat_x_assum `MEM ci env.consts` mp_tac >> qpat_x_assum `env = _` SUBST1_TAC >>
      simp [CL_Driver_mem_streamEnv_consts, CL_Env_empty_def]) >>
  `CL_basisNamesOk d` by res_tac >>
  (* the name is reserved, and none of the quotient package's *)
  `MEM n CL_reservedBasisNames` by metis_tac [pinned_names_reserved] >>
  `!k cv. CL_ConstantInfo_name (CL_quotAt k cv) <> n` by
     (simp [CL_quotAt_def, CL_Verify_atLps_name] >> metis_tac [pinned_names_not_quot]) >>
  qpat_x_assum `CL_Cached_checkDeclsWith _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `CL_Cached_DeclsRun _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `env = _` kall_tac >>
  Cases_on `d`
  >~ [`CL_Declaration_indDecl block nP`]
  >- (qexistsl_tac [`block`, `nP`] >>
      conj_tac >- metis_tac [CL_Cached_mem_sideRecords_ind] >>
      (* the name is one of the block's *)
      sg `MEM n (MAP (\x. CL_ConstantInfo_name x) block)`
      >- (qpat_x_assum `MEM ci (CL_declConstants _)` mp_tac >>
          simp [CL_declConstants_def] >>
          Cases_on `CL_readBlock nP block` >> simp [] >>
          rename1 `CL_readBlock nP block = CL_Except_ok p` >>
          drule CL_readBlock_names >> strip_tac >> disch_tac >>
          `MEM (CL_ConstantInfo_name ci) (MAP (\x. CL_ConstantInfo_name x) (CL_blockConstants p))` by
            (simp [MEM_MAP] >> metis_tac []) >>
          pop_assum mp_tac >>
          REWRITE_TAC [CL_Cached_blockConstants_names, MEM_APPEND] >>
          simp [MEM_MAP] >> strip_tac >> metis_tac []) >>
      qpat_x_assum `CL_basisNamesOk _` mp_tac >>
      simp [CL_basisNamesOk_def] >>
      Cases_on `CL_basisNameHit block` >> simp []
      >- (simp [EVERY_MEM] >> fs [MEM_MAP] >> metis_tac []) >>
      (* the block is the pinned block its names say, and the name says which *)
      rename1 `CL_basisNameHit block = SOME kind'` >>
      drule basisNameHit_some >> strip_tac >>
      `kind' = kind` by metis_tac [pinned_names_unique] >>
      simp [CL_pinListOk_def]) >>
  qpat_x_assum `MEM ci (CL_declConstants _)` mp_tac >>
  qpat_x_assum `CL_basisNamesOk _` mp_tac >>
  simp [CL_declConstants_def, CL_basisNamesOk_def] >>
  rw [] >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_ConstantInfo_name_def]
QED

Theorem dropCaps_cv[local]:
  !c. CL_ConstantInfo_toConstantVal (CL_ConstantInfo_dropCaps c) = CL_ConstantInfo_toConstantVal c
Proof
  Cases >> simp [CL_ConstantInfo_dropCaps_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.pinCopyOk_cv  Verify_IsModelRecords.lean:797 *)
Theorem CL_Cached_pinCopyOk_cv:
  !(c:CL_ConstantInfo) (pin:CL_ConstantInfo).
    CL_pinCopyOk c pin ==>
    CL_ConstantInfo_dropCaps pin = pin ==>
    CL_ConstantInfo_toConstantVal c =
      CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams) /\
    CL_Name_nodup (CL_ConstantInfo_toConstantVal c).levelParams /\
    LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = LENGTH (CL_ConstantInfo_toConstantVal pin).levelParams
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_all CL_pinCopyOk_dropCaps >> disch_tac >>
  fs [CL_pinCopyOk_def] >> metis_tac [dropCaps_cv]
QED

(* The pin of `False.rec` at one level-parameter name is the standard record (`rfl` in Lean). *)
Theorem falseRec_at[local]:
  !p. CL_ConstantVal_atLps (CL_ConstantInfo_toConstantVal CL_falseRecA) [p] =
      (<| name := CL_Name_str CL_falseName (CL_Str "rec") ; levelParams := [p] ;
          type := CL_falseRecType (CL_Level_param p) |> : CL_ConstantVal)
Proof
  gen_tac >> EVAL_TAC
QED

(* Lean: ConLeche.Cached.checkDecls_declaresFalse  Verify_IsModelRecords.lean:809 *)
Theorem CL_Cached_checkDecls_declaresFalse:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (justify:CL_Env option) (env:CL_Env).
    CL_Cached_checkDeclsWith mode pins maxNatSize ds justify = CL_Except_ok env ==>
    IS_SOME (CL_Env_findQ env CL_falseName) ==>
    CL_DeclaresFalse (\(x:CL_ConstantInfo). MEM x (CL_constantsOf ds))
Proof
  rpt strip_tac >>
  drule CL_Cached_checkDecls_pinned >>
  disch_then (qspecl_then [`CL_BasisKind_falseK`, `CL_falseName`] mp_tac) >>
  impl_tac
  >- (conj_tac >- simp [CL_Cached_pinnedKinds_def] >> conj_tac >- EVAL_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  fs [CL_BasisKind_decls_def, CL_falseBasis_def] >>
  Cases_on `block` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_listBeqBy CL_pinCopyOk rest1 [CL_falseRecA]` >>
  Cases_on `rest1` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_listBeqBy CL_pinCopyOk rest2 []` >>
  Cases_on `rest2` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b2 CL_falseRecA` >>
  drule CL_Cached_pinCopyOk_cv >> impl_tac >- EVAL_TAC >> strip_tac >>
  `?p. (CL_ConstantInfo_toConstantVal b2).levelParams = [p]` by
    (qpat_x_assum `LENGTH _ = LENGTH _` mp_tac >> EVAL_TAC >>
     Cases_on `(CL_ConstantInfo_toConstantVal b2).levelParams` >> simp [] >>
     rename1 `LENGTH tl1 = 0` >> Cases_on `tl1` >> simp []) >>
  simp [CL_DeclaresFalse_def, CL_HasConstant_def] >>
  qexistsl_tac [`p`, `b2`] >> conj_tac
  >- (simp [CL_mem_constantsOf] >>
      first_assum (fn th =>
        if can (match_term ``MEM (CL_Declaration_indDecl a b) ds``) (concl th)
        then EXISTS_TAC (rand (rator (concl th))) else NO_TAC) >>
      simp [CL_Declaration_constants_def]) >>
  qpat_x_assum `CL_ConstantInfo_toConstantVal b2 = _` mp_tac >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  simp [CL_Verify_atLps_cv, falseRec_at]
QED
