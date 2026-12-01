Theory CL_Model_Rules_EtaSoundKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem etaSide_entry_wellDenoted[local]:
  !L env m phi TT j (entry:CL_ProjEntry) us rho tsa ba.
    CL_Model_TowerEntryLaw L env m phi TT j entry ==>
    LENGTH us = LENGTH entry.levelParams ==>
    LENGTH tsa = entry.numParams ==>
    CL_Semantics_WellDenoted L rho
      (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) tsa) ==>
    CL_Semantics_interp L rho
      (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) tsa) <>
      CL_SetTheory_pt L ==>
    CL_Semantics_WellDenoted L rho ba ==>
    L.Mem (CL_Semantics_interp L rho ba)
      (CL_Semantics_interp L rho
        (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) tsa)) ==>
    CL_Semantics_interp L rho ba <> CL_SetTheory_pt L ==>
    CL_Semantics_WellDenoted L rho (CL_Verify_projNV (j + 1) ba)
Proof
  rpt gen_tac >> strip_tac >> rpt disch_tac >>
  qpat_x_assum `CL_Model_TowerEntryLaw _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_TowerEntryLaw_def]) >>
  qpat_x_assum `!us. LENGTH us = LENGTH (entry:CL_ProjEntry).levelParams ==> _`
    (qspec_then `us` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  `CL_Model_Rules_PiChain (LENGTH (tsa ++ [ba])) Ta` by
    (asm_simp_tac std_ss [LENGTH_APPEND, LENGTH] >>
     match_mp_tac (Q.SPECL [`env`, `phi`, `m`, `(entry:CL_ProjEntry).numParams + 1`, `0`,
       `CL_projTele (entry.numParams + 1)
         (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)`, `Ta`]
       CL_Model_Rules_piChain_of_stripPis |> REWRITE_RULE [AND_IMP_INTRO]) >>
     asm_simp_tac (srw_ss ()) [CL_projTele_stripPis]) >>
  drule CL_Model_Rules_peelPis_of_piChain >> strip_tac >>
  qpat_x_assum `!rho vs x rest. _ ==> _`
    (qspecl_then [`rho`, `tsa`, `ba`, `rest`] mp_tac) >>
  asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Model.Rules.etaSide  Model_Rules_EtaSoundKit.lean:40 *)
Theorem CL_Model_Rules_etaSide:
  !L env m phi.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env m ==>
    CL_Model_Rules_RulesInputs L env m phi ==>
    !d Deltaa TT (cvT:CL_ConstantVal) (caps:CL_IndCaps) us'
       (tbl:CL_ProjTable) (cvC:CL_ConstantVal) nPc nFc cT targs b tsa ba.
      CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
      caps.eta ==>
      CL_Env_findTableQ env TT = SOME tbl ==>
      CL_Env_findQ env tbl.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc cT) ==>
      LENGTH us' = LENGTH cvT.levelParams ==>
      LENGTH targs = tbl.numParams ==>
      CL_Model_Rules_Frame d b ==>
      CL_Model_CtxOkS L env m phi d Deltaa b ==>
      CL_Verify_denote m env phi d b = SOME ba ==>
      CL_Verify_DenoteSpine m env phi d targs tsa ==>
      ?ps.
        CL_Verify_DenoteSpine m env phi d (CL_etaProjs TT b tbl.numFields) ps /\
        (!x. MEM x (CL_etaProjs TT b tbl.numFields) ==>
             CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x /\
             (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves b))) /\
        ?TCa.
          CL_Verify_denote m env phi 0
            (CL_Expr_instantiateLevelParams cvC.levelParams us' cvC.type) = SOME TCa /\
          !rho.
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Model_LeavesGr L env m phi d b rho ==>
            (!x. MEM x targs ==> CL_Model_LeavesGr L env m phi d x rho) ==>
            CL_Semantics_WellDenoted L rho
              (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi cvT.levelParams us')) tsa) ==>
            CL_Semantics_interp L rho
              (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi cvT.levelParams us')) tsa) <>
              CL_SetTheory_pt L ==>
            CL_Semantics_WellDenoted L rho ba ==>
            L.Mem (CL_Semantics_interp L rho ba)
              (CL_Semantics_interp L rho
                (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi cvT.levelParams us')) tsa)) ==>
            CL_Semantics_interp L rho ba <> CL_SetTheory_pt L ==>
            (!x. MEM x (CL_etaProjs TT b tbl.numFields) ==>
                 CL_Model_LeavesGr L env m phi d x rho) /\
            (!x. MEM x ps ==> CL_Semantics_WellDenoted L rho x) /\
            CL_Semantics_interp L rho ba =
              FOLDL (CL_SetTheory_app L)
                (CL_Semantics_interp L rho (m tbl.ctor (CL_Level_substFn phi cvT.levelParams us')))
                (MAP (CL_Semantics_interp L rho) (tsa ++ ps)) /\
            ?restC. CL_Model_TeleFit L rho TCa (MAP (CL_Semantics_interp L rho) (tsa ++ ps)) restC
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_TowerOk L env m phi` by fs [CL_Model_Rules_RulesInputs_def] >>
  `CL_Model_TowerTableLaw L env m phi TT tbl` by
    (fs [CL_Model_TowerOk_def] >> metis_tac []) >>
  `cvT.levelParams = tbl.levelParams /\ CL_Model_TowerEtaLaw L env m phi TT tbl` by
    (qpat_x_assum `CL_Model_TowerTableLaw _ _ _ _ _ _` mp_tac >>
     asm_simp_tac (srw_ss ()) [CL_Model_TowerTableLaw_def]) >>
  qpat_x_assum `(cvT:CL_ConstantVal).levelParams = (tbl:CL_ProjTable).levelParams`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  qpat_x_assum `CL_Model_TowerEtaLaw _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_TowerEtaLaw_def]) >>
  disch_then (qspecl_then [`cvT`, `caps`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `us'` mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  `?TCa.
    CL_Verify_denote m env phi 0
      (CL_Expr_instantiateLevelParams cvC.levelParams us' cvC.type) = SOME TCa /\
    !rho ts x. LENGTH ts = tbl.numParams ==>
      CL_Model_FamFit L rho (m TT (CL_Level_substFn phi tbl.levelParams us')) ts ==>
      L.Mem x (FOLDL (CL_SetTheory_app L)
        (CL_Semantics_interp L rho (m TT (CL_Level_substFn phi tbl.levelParams us'))) ts) ==>
      x <> CL_SetTheory_pt L ==>
      ?restC. CL_Model_TeleFit L rho TCa
        (ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST tbl.numFields)) restC` by
     (qpat_x_assum `caps.eta ==> _` mp_tac >>
      asm_simp_tac std_ss [CL_Model_EtaCoherent_def] >>
      disch_then (qspecl_then [`cvC`, `nPc`, `nFc`, `cT`] mp_tac) >>
      asm_simp_tac std_ss []) >>
  `!j. j < tbl.numFields ==> CL_Env_findProjQ env TT j = SOME (CL_ProjTable_entry tbl j)` by
    metis_tac [CL_Env_findProjQ_of_table] >>
  `LENGTH tsa = tbl.numParams` by metis_tac [CL_Verify_DenoteSpine_length] >>
  qexists_tac `MAP (\j. CL_Verify_projNV (j + 1) ba) (COUNT_LIST tbl.numFields)` >>
  REWRITE_TAC [CL_Model_Rules_etaProjs_eq] >> conj_tac
  >- (irule CL_Verify_DenoteSpine_map_list >>
      rw [MEM_COUNT_LIST] >> metis_tac [CL_Verify_denote_proj_tower]) >>
  conj_tac
  >- (simp [MEM_MAP] >> rpt strip_tac >>
      gvs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def,
        CL_Model_CtxOkS_def]) >>
  qexists_tac `TCa` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  conj_tac
  >- (simp [MEM_MAP] >> rpt strip_tac >> gvs [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def] >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (simp [MEM_MAP, MEM_COUNT_LIST] >> rpt strip_tac >>
      qpat_x_assum `x = CL_Verify_projNV _ _` SUBST_ALL_TAC >>
      rename1 `j < tbl.numFields` >>
      `CL_Model_TowerEntryLaw L env m phi TT j (CL_ProjTable_entry tbl j)` by
        metis_tac [CL_Model_TowerOk_def] >>
      match_mp_tac (Q.SPECL [`L`, `env`, `m`, `phi`, `TT`, `j`,
        `CL_ProjTable_entry tbl j`, `us'`, `rho`, `tsa`, `ba`] etaSide_entry_wellDenoted
        |> SIMP_RULE std_ss [AND_IMP_INTRO]) >>
      asm_simp_tac (srw_ss ()) [CL_ProjTable_entry_def]) >>
  `CL_Model_FamFit L rho (m TT (CL_Level_substFn phi tbl.levelParams us'))
    (MAP (CL_Semantics_interp L rho) tsa)` by
    (rw [CL_Model_FamFit_def] >> qexists_tac `tsa` >> fs []) >>
  `L.Mem (CL_Semantics_interp L rho ba)
     (FOLDL (CL_SetTheory_app L)
       (CL_Semantics_interp L rho (m TT (CL_Level_substFn phi tbl.levelParams us')))
       (MAP (CL_Semantics_interp L rho) tsa))` by
    (qpat_x_assum `L.Mem _ (CL_Semantics_interp _ _ (CL_Term_Term_mkAppN _ _))` mp_tac >>
     asm_simp_tac std_ss [CL_Semantics_interp_mkAppN, FOLDL_MAP]) >>
  `MAP (CL_Semantics_interp L rho)
    (MAP (\j. CL_Verify_projNV (j + 1) ba) (COUNT_LIST tbl.numFields)) =
    MAP (\j. CL_SetTheory_Tower_projS L (j + 1) (CL_Semantics_interp L rho ba))
      (COUNT_LIST tbl.numFields)` by
    asm_simp_tac (srw_ss ()) [MAP_MAP_o, o_DEF, CL_Semantics_projNV_interp] >>
  REWRITE_TAC [MAP_APPEND] >>
  qpat_x_assum `MAP _ (MAP _ _) = _` (fn th => REWRITE_TAC [th]) >>
  conj_tac
  >- (qpat_x_assum `!rho ts x. _ ==> _ ==> _ ==> x = _`
      (qspecl_then [`rho`, `MAP (CL_Semantics_interp L rho) tsa`,
        `CL_Semantics_interp L rho ba`] mp_tac) >> asm_simp_tac std_ss [LENGTH_MAP]) >>
  qpat_x_assum `!rho ts x. _ ==> _ ==> _ ==> _ ==> ?restC. _`
    (qspecl_then [`rho`, `MAP (CL_Semantics_interp L rho) tsa`, `CL_Semantics_interp L rho ba`] mp_tac) >>
  asm_simp_tac std_ss [LENGTH_MAP]
QED
