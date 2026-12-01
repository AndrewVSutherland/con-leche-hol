Theory CL3_Model_Inductives_BlockAssembly_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Kernel_Basis_Names CLT3_Kernel_Level CLT3_Kernel_Error CLT_Semantics_Interp
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Env CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT3_Kernel_CheckerBase CLT_Model_Currency CL_Verify_Level_1 CLT_Verify_Denote
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Inductives_BlockInv_1
  CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_StreamRecsSem_1
  CL3_Model_Inductives_StreamRecsSem_2 CL3_Model_Inductives_StreamRecsSem_3
  CL3_Model_Inductives_StreamRecsSem_4 CL3_Model_Inductives_StreamRecsSem_5
  CL3_Model_Inductives_StreamRecsSem_6 CL3_Kernel_TypeChecker_1 CL3_Verify_Extend_Inversions_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockStageFormer_1
  CL3_Model_Inductives_BlockStageFormer_2 CL3_Model_Inductives_BlockStageFormer_3 CL3_Kernel_CheckerBase_1
  CL3_Verify_BridgeWfImp_1 CL3_Model_Inductives_BlockAssembly_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockFormerFacts  Model_Inductives_BlockAssembly.lean:63 *)
Definition CL_Model_BlockFormerFacts_def:
  CL_Model_BlockFormerFacts (L:'V CL_SetTheory_ops) (env:CL_Env) mp (q:CL_BlockShape)
    (dcl:CL_ConstantVal list)
    (formers:CL_ConstantVal list)
    (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list)
    (sOf:num -> CL_Level) <=>
    LENGTH formers = CL_BlockShape_k q /\
    LENGTH dcl = LENGTH formers /\
    (!(m:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
       oEL m dcl = SOME cvS ==> oEL m formers = SOME cvTa ==> CL_Model_FormerDeclared L env mp cvS cvTa) /\
    (!(m:num) (cvTa:CL_ConstantVal).
       oEL m formers = SOME cvTa ==>
       cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==> cvTa.levelParams = CL_BlockShape_lps q) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==> CL_Env_findQ env cvTa.name = NONE) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==> CL_Expr_constsResolve env cvTa.type) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==> ~MEM cvTa.name CL_reservedBasisNames) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==> ~CL_natOpName cvTa.name) /\
    (!(m:num) (cvTa:CL_ConstantVal).
       oEL m formers = SOME cvTa ==>
       ~CL_Expr_hasFvar cvTa.type /\
       CL_Expr_allLevelParamsDefined cvTa.levelParams cvTa.type /\
       CL_Expr_looseBVarsBounded 0 cvTa.type) /\
    (!(m:num) (cvTa:CL_ConstantVal).
       oEL m formers = SOME cvTa ==>
       (?(bs:CL_Expr list).
          CL_Expr_stripPis (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) m 0) cvTa.type =
            SOME (bs, CL_Expr_sort (sOf m)))) /\
    (!(m:num) (psi:CL_Name -> num). CL_Level_eval psi (sOf m) = CL_Level_eval psi q.resSort) /\
    (!(m:num) (cvTa:CL_ConstantVal).
       oEL m formers = SOME cvTa ==>
       CL_Model_FormerData L env mp cvTa (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) m 0) q.resSort
         (ppsOf m)) /\
    (!(m:num). oEL m formers = NONE ==> (!(psi:CL_Name -> num). ppsOf m psi = [])) /\
    (!(m1:num) (m2:num).
       m1 < CL_BlockShape_k q ==>
       m2 < CL_BlockShape_k q ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m1 psi))) rho <=>
            CL_Semantics_Sat L (REVERSE (TAKE q.nP (ppsOf m2 psi))) rho))
End

Theorem block_assembly_oEL_map:
  !f xs i. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

Theorem block_assembly_oEL_mem:
  oEL i xs = SOME x ==> MEM x xs
Proof
  rw [oEL_EQ_EL] >> metis_tac [EL_MEM]
QED

Theorem block_assembly_runs:
  CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms0 =
    CL_Except_ok (cv0,s0) /\
  CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env nP rest =
    CL_Except_ok cvs /\
  CL_checkBlockAgree_CheckM (CL_fueledOps mode FF) env nP cv0 s0 cvs =
    CL_Except_ok () ==>
  !i.
    CL_Level_eval psi (CL_List_getD (MAP SND ((cv0,s0)::cvs)) i s0) =
      CL_Level_eval psi s0 /\
    !ms. oEL i (ms0::rest) = SOME ms ==>
      ?r. oEL i ((cv0,s0)::cvs) = SOME r /\
          CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms =
            CL_Except_ok r
Proof
  strip_tac >>
  drule_then strip_assume_tac CL_checkBlockTeles_inv >>
  drule_then (fn th =>
    let val th = SPEC_ALL th
        val hyp = fst (dest_imp (concl th))
    in assume_tac (GEN_ALL (DISCH hyp (CONJUNCT1 (UNDISCH th)))) end)
    CL_checkBlockAgree_inv >>
  Cases_on `i`
  >- simp [oEL_def, CL_List_getD_def, CL_Option_getD_def] >>
  rename1 `oEL (SUC j) _` >>
  conj_tac
  >- (simp [CL_List_getD_def, oEL_def, block_assembly_oEL_map] >>
      Cases_on `oEL j cvs` >> simp [CL_Option_getD_def] >>
      qpat_x_assum `oEL j cvs = SOME _` (assume_tac o MATCH_MP block_assembly_oEL_mem) >>
      qpat_x_assum `!qq. MEM qq cvs ==> _` (drule_then (irule o MATCH_MP CL_Level_isEquiv_sound))) >>
  fs [oEL_def]
QED

Theorem block_assembly_declared:
  CL_SetTheory L /\ CL_Model_EnvModel L env (FST mp) /\
  CL_Model_EnvModelM L env (FST mp) (SND mp) /\
  CL_MemberAt FF env nP ms /\
  CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF)
    env ms.cvT F F F = CL_Except_ok () /\
  CL_Model_FormerData L env (FST mp) ms.cvT n res pps ==>
  CL_Model_FormerDeclared L env (FST mp) ms.declared ms.cvT
Proof
  strip_tac >>
  qpat_x_assum `CL_MemberAt _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_MemberAt_def]) >>
  `~CL_Expr_hasFvar ms.cvT.type /\
   CL_Expr_allLevelParamsDefined ms.cvT.levelParams ms.cvT.type /\
   CL_Expr_constsResolve env ms.cvT.type /\
   CL_Expr_looseBVarsBounded 0 ms.cvT.type` by
    (irule CL_checkConstantVal_typeWF >> metis_tac [])
  >- ( `CL_LitShapeAt ms.cvT` by metis_tac [CL_checkConstantVal_litShapeAt] >>
      `CL_Model_FormerDeclared L env (FST mp) ms.cvT ms.cvT` by
        (irule CL_Model_FormerDeclared_refl >> metis_tac []) >> metis_tac []) >>
  `!psi. ?Ts Tr.
    CL_Verify_denote (FST mp) env psi 0 ms.declared.type = SOME Ts /\
    CL_Verify_denote (FST mp) env psi 0 ms.cvT.type = SOME Tr /\
    (!rho. CL_Model_WellDenotedTy L rho Ts) /\
    (!rho. CL_Model_WellDenotedTy L rho Tr) /\
    (!rho. CL_Semantics_interp L rho Ts = CL_Semantics_interp L rho Tr)` by
    (rpt gen_tac >> irule CL_Model_storedFormer_sem >> metis_tac []) >>
  `~CL_Expr_hasFvar ms.declared.type /\
   CL_Expr_allLevelParamsDefined ms.declared.levelParams ms.declared.type /\
   CL_Expr_constsResolve env ms.declared.type /\
   CL_Expr_looseBVarsBounded 0 ms.declared.type` by
    (irule CL_checkConstantVal_typeWF >> metis_tac []) >>
  `CL_LitShapeAt ms.declared` by metis_tac [CL_checkConstantVal_litShapeAt] >>
  simp [CL_Model_FormerDeclared_def] >> metis_tac []
QED

Theorem block_assembly_lps:
  CL_BlockShape_lps (CL_BlockShape_withSort p s) = CL_BlockShape_lps p
Proof
  simp [CL_BlockShape_lps_def, CL_BlockShape_withSort_def]
QED

(* Lean: ConLeche.Model.blockFormerFacts_of  Model_Inductives_BlockAssembly.lean:115 *)
Theorem CL_Model_blockFormerFacts_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (envI:CL_Env) (p0:CL_BlockShape) (isRec:bool) (q:CL_BlockShape) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 isRec =
         CL_Except_ok (envI, q) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ms.cvT.levelParams = CL_BlockShape_lps p0) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_MemberAt FF env p0.nP ms) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ~MEM ms.cvT.name CL_reservedBasisNames) ==>
       (?(ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (sOf:num -> CL_Level).
          CL_Model_BlockFormerFacts L env (FST mp) q (MAP (\(x:CL_MemberShape). x.declared) p0.members)
            (CL_BlockShape_formers q)
            ppsOf
            sOf))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >> rpt disch_tac >>
  drule_then strip_assume_tac CL_checkBlockInds_shape >>
  drule_then strip_assume_tac CL_checkBlockTeles_inv >>
  `CL_BlockShape_formers p0 = cvTa0 :: MAP FST cvs` by
    metis_tac [CL_checkBlockInds_teles] >>
  `!i psi. CL_Level_eval psi (CL_List_getD (s0 :: MAP SND cvs) i s0) =
       CL_Level_eval psi s0 /\
       !ms. oEL i p0.members = SOME ms ==>
         ?r. oEL i ((cvTa0,s0)::cvs) = SOME r /\
             CL_checkBlockTele_CheckM (CL_fueledOps CL_CheckMode_verified FF)
                 env p0.nP ms = CL_Except_ok r` by
    (rpt gen_tac >> ONCE_ASM_REWRITE_TAC [] >>
     irule (SIMP_RULE (srw_ss()) [] block_assembly_runs) >> metis_tac []) >>
  qabbrev_tac `sOf = \i. CL_List_getD (s0 :: MAP SND cvs) i s0` >>
  `!i psi. CL_Level_eval psi (sOf i) = CL_Level_eval psi s0` by
    metis_tac [] >>
  `!i ms. oEL i p0.members = SOME ms ==>
     CL_checkBlockTele_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0.nP ms =
       CL_Except_ok (ms.cvT,sOf i)` by
    (rpt strip_tac >>
     qpat_x_assum `!i psi. _ /\ _` (qspecl_then [`i`, `\_:CL_Name. 0`] strip_assume_tac) >>
     first_x_assum (drule_then strip_assume_tac) >> PairCases_on `r` >>
     `oEL i (CL_BlockShape_formers p0) = SOME ms.cvT` by
       (PURE_REWRITE_TAC [CL_BlockShape_formers_def, block_assembly_oEL_map] >> simp []) >>
     `oEL i (CL_BlockShape_formers p0) = SOME r0` by
       (`cvTa0 :: MAP FST cvs = MAP FST ((cvTa0,s0)::cvs)` by simp [] >>
        qpat_x_assum `CL_BlockShape_formers p0 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
        pop_assum SUBST1_TAC >> simp [block_assembly_oEL_map]) >>
     `sOf i = r1` by
       (qunabbrev_tac `sOf` >>
        `s0 :: MAP SND cvs = MAP SND ((cvTa0,s0)::cvs)` by simp [] >>
        pop_assum SUBST1_TAC >>
        simp [CL_List_getD_def, block_assembly_oEL_map, CL_Option_getD_def]) >>
     gvs []) >>
  qpat_x_assum `p0.members = _` (K ALL_TAC) >>
  qpat_x_assum `CL_BlockShape_formers p0 = _` (K ALL_TAC) >>
  `!i ms. oEL i p0.members = SOME ms ==>
     CL_Env_findQ env ms.cvT.name = NONE /\
     CL_Expr_constsResolve env ms.cvT.type /\
     ~CL_natOpName ms.cvT.name /\
     ~CL_Expr_hasFvar ms.cvT.type /\
     CL_Expr_allLevelParamsDefined ms.cvT.levelParams ms.cvT.type /\
     CL_Expr_looseBVarsBounded 0 ms.cvT.type /\
     (?bs. CL_Expr_stripPis (p0.nP + ms.nIdx) ms.cvT.type =
             SOME (bs, CL_Expr_sort (sOf i))) /\
     ?pps. CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) s0 pps /\
           CL_Model_FormerDeclared L env (FST mp) ms.declared ms.cvT` by
    (rpt gen_tac >> disch_tac >>
     `MEM ms p0.members` by metis_tac [block_assembly_oEL_mem] >>
     qpat_x_assum `!i ms. _ ==> CL_checkBlockTele_CheckM _ _ _ _ = _`
       (drule_then (strip_assume_tac o MATCH_MP CL_checkBlockTele_shape)) >>
     qpat_x_assum `ms.cvT = cvT` (SUBST_ALL_TAC o SYM) >>
     drule_then strip_assume_tac CL_checkConstantVal_inv >>
     drule_then assume_tac CL_checkConstantVal_opName_false >>
     conj_tac >- simp [] >> conj_tac >- simp [] >>
     conj_tac >- simp [] >> conj_tac >- simp [] >>
     conj_tac >- simp [] >> conj_tac >- simp [] >>
     conj_tac >- metis_tac [] >>
     `?pps. CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) (sOf i) pps`
       by (irule CL_Model_formerData_of >> metis_tac []) >>
     `CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) s0 pps`
       by metis_tac [CL_Model_FormerData_congr_sort] >>
     qexists_tac `pps` >> simp [] >>
     `CL_MemberAt FF env p0.nP ms` by metis_tac [] >>
     irule block_assembly_declared >> metis_tac []) >>
  `!i. ?pps. (!ms. oEL i p0.members = SOME ms ==>
      CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) s0 pps) /\
      (oEL i p0.members = NONE ==> !psi. pps psi = [])` by
    (gen_tac >> Cases_on `oEL i p0.members` >> simp []
     >- (qexists_tac `\_. []` >> simp []) >>
     metis_tac []) >>
  qabbrev_tac `ppsOf = \i. @pps. (!ms. oEL i p0.members = SOME ms ==>
      CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) s0 pps) /\
      (oEL i p0.members = NONE ==> !psi. pps psi = [])` >>
  `!i. (!ms. oEL i p0.members = SOME ms ==>
      CL_Model_FormerData L env (FST mp) ms.cvT (p0.nP + ms.nIdx) s0 (ppsOf i)) /\
      (oEL i p0.members = NONE ==> !psi. ppsOf i psi = [])` by
    (gen_tac >> qunabbrev_tac `ppsOf` >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
     qpat_x_assum `!i. ?pps. _` (qspec_then `i` (ACCEPT_TAC o SELECT_RULE))) >>
  `!i cvTa. oEL i (CL_BlockShape_formers p0) = SOME cvTa ==>
     CL_Model_FormerData L env (FST mp) cvTa
       (p0.nP + CL_List_getD (CL_BlockShape_nIdxs p0) i 0) s0 (ppsOf i)` by
    (rpt gen_tac >> simp [CL_BlockShape_formers_def, block_assembly_oEL_map,
                          CL_BlockShape_nIdxs_def, CL_List_getD_def] >>
     Cases_on `oEL i p0.members` >> simp [CL_Option_getD_def] >> metis_tac []) >>
  `!i j. i < LENGTH (CL_BlockShape_formers p0) ==>
          j < LENGTH (CL_BlockShape_formers p0) ==> !psi rho.
    CL_Semantics_Sat L (REVERSE (TAKE p0.nP (ppsOf i psi))) rho <=>
    CL_Semantics_Sat L (REVERSE (TAKE p0.nP (ppsOf j psi))) rho` by
    (qpat_x_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_blockParamsIff) >>
     disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`FF`, `p0`, `isRec`, `envI`, `q`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`\i. p0.nP + CL_List_getD (CL_BlockShape_nIdxs p0) i 0`,
                             `s0`, `ppsOf`] mp_tac) >>
     simp []) >>
  qpat_x_assum `q = CL_BlockShape_withSort _ _` SUBST_ALL_TAC >>
  qexistsl_tac [`ppsOf`, `sOf`] >>
  PURE_REWRITE_TAC [CL_Model_BlockFormerFacts_def, block_assembly_lps] >>
  simp [CL_BlockShape_withSort_def,
        CL_BlockShape_k_def, CL_BlockShape_formers_def, CL_BlockShape_nIdxs_def,
        CL_BlockShape_memberNames_def, block_assembly_oEL_map, CL_List_getD_def] >>
  rpt conj_tac >> rpt gen_tac >>
  TRY (rename1 `oEL m p0.members` >> Cases_on `oEL m p0.members` >>
       simp [CL_Option_getD_def]) >>
  metis_tac [block_assembly_oEL_mem]
QED
