Theory CL_Model_Rules_DefEqSound_5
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
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1
  CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_PropRead_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_DefEqStep_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1
  CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3 CL_Model_Rules_EtaSoundKit_1
  CL_Model_Rules_ProofFastSound_1 CL_Model_Rules_ProofFastSound_2 CL_Model_Rules_ProofFastSound_3
  CL_Model_Rules_DefEqSound_1 CL_Model_Rules_DefEqSound_2 CL_Model_Rules_DefEqSound_3
  CL_Model_Rules_DefEqSound_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.DefEq.structEta_sound  Model_Rules_DefEqSound.lean:545 *)
Theorem CL_Model_Rules_DefEq_structEta_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d a b tb wtb c us cvc cnP cnF cT TT us' cvT caps tbl.
    CL_Model_Rules_InferSemIO L env m phi d b tb ==>
    CL_Model_Rules_RedSem L env m phi d tb wtb ==>
    CL_Rules_Red env d tb wtb ==>
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_Env_findTableQ env TT = SOME tbl ==>
    (caps:CL_IndCaps).eta ==>
    (tbl:CL_ProjTable).ctor = c ==>
    LENGTH (CL_Expr_getAppArgs wtb) = (tbl:CL_ProjTable).numParams ==>
    LENGTH us' = LENGTH (cvT:CL_ConstantVal).levelParams ==>
    (cvc:CL_ConstantVal).levelParams = (cvT:CL_ConstantVal).levelParams ==>
    CL_Level_isEquivList us us' = SOME T ==>
    CL_Model_Rules_DefEqListSem L env m phi d (TAKE (tbl:CL_ProjTable).numParams (CL_Expr_getAppArgs a)) (CL_Expr_getAppArgs wtb) ==>
    CL_Model_Rules_DefEqListSem L env m phi d (DROP (tbl:CL_ProjTable).numParams (CL_Expr_getAppArgs a)) (CL_etaProjs TT b (tbl:CL_ProjTable).numFields) ==>
    CL_Model_Rules_DefEqSem L env m phi d a b
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  rewrite_tac [CL_Model_Rules_DefEqSem_def] >> rpt gen_tac >>
  rpt (disch_tac ORELSE gen_tac) >>
  (* The neutral side inhabits a graded type that stays equal under reduction. *)
  ‘?tba. CL_Model_Rules_Frame d tb /\ CL_Model_Rules_LeavesSub tb b /\
      CL_Verify_denote m env phi d tb = SOME tba /\
      CL_Model_Rules_IORelN L env m phi d b tb rho (CL_Semantics_interp L rho ba)’ by
    (fs[CL_Model_Rules_InferSemIO_def] >> metis_tac[]) >>
  ‘CL_Model_Rules_IOMem L env m phi d tb rho (CL_Semantics_interp L rho ba)’ by
    (fs[CL_Model_Rules_IORelN_def] >>
     metis_tac[CL_Model_Rules_IORel_mem_of_red, CL_Model_Rules_not_forallE_of_getAppFn]) >>
  ‘CL_Model_WellDenotedTy L rho tba /\
   L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho tba)’ by
    metis_tac[CL_Model_Rules_IOMem_of_reading] >>
  ‘CL_Semantics_interp L rho tba <> CL_SetTheory_pt L’ by
    metis_tac[CL_Model_WellDenotedTy_ne_pt] >>
  ‘CL_Semantics_WellDenoted L rho tba’ by fs[CL_Model_WellDenotedTy_def] >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa tb /\ CL_Model_LeavesGr L env m phi d tb rho’ by
    metis_tac[CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  ‘?wtba. CL_Model_Rules_Frame d wtb /\ CL_Model_Rules_LeavesSub wtb tb /\
      CL_Verify_denote m env phi d wtb = SOME wtba /\
      CL_Semantics_WellDenoted L rho wtba /\
      CL_Semantics_interp L rho tba = CL_Semantics_interp L rho wtba’ by
    (fs[CL_Model_Rules_RedSem_def] >> metis_tac[]) >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa wtb /\ CL_Model_LeavesGr L env m phi d wtb rho’ by
    metis_tac[CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  ‘CL_Semantics_interp L rho wtba <> CL_SetTheory_pt L /\
   L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho wtba)’ by fs[] >>
  (* Read the two application spines and identify their constant heads. *)
  ‘!e n ls v. CL_Expr_getAppFn e = CL_Expr_const n ls ==>
      CL_Verify_denote m env phi d e = SOME v ==>
      ?f xs. CL_Verify_denote m env phi d (CL_Expr_const n ls) = SOME f /\
        CL_Verify_DenoteSpine m env phi d (CL_Expr_getAppArgs e) xs /\
        v = CL_Term_Term_mkAppN f xs’ by
    (rpt strip_tac >> irule CL_Verify_denote_mkAppN_inv >>
     PURE_REWRITE_TAC [GSYM (ASSUME “CL_Expr_getAppFn e = CL_Expr_const n ls”), CL_Expr_mkAppN_getApp] >>
     first_assum ACCEPT_TAC) >>
  first_x_assum (fn th =>
    (qspecl_then [‘wtb’, ‘TT’, ‘us'’, ‘wtba’] mp_tac th >> impl_tac >- first_assum ACCEPT_TAC) >>
    (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (Q.X_CHOOSE_THEN ‘ft’ (Q.X_CHOOSE_THEN ‘tsa’ strip_assume_tac)) >>
    (qspecl_then [‘a’, ‘c’, ‘us’, ‘aa’] mp_tac th >> impl_tac >- first_assum ACCEPT_TAC) >>
    (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (Q.X_CHOOSE_THEN ‘fc’ (Q.X_CHOOSE_THEN ‘asa’ strip_assume_tac))) >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Expr_const TT _) = SOME ft’ mp_tac >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Expr_const c _) = SOME fc’ mp_tac >>
  simp[Once CL_Verify_denote_def, CL_ConstantInfo_toConstantVal_def] >>
  simp[Once CL_Verify_denote_def, CL_ConstantInfo_toConstantVal_def] >>
  strip_tac >> strip_tac >>
  ‘CL_Level_substFn phi cvc.levelParams us = CL_Level_substFn phi cvT.levelParams us'’ by
    (simp[] >> irule CL_Level_substFn_congr >> metis_tac[CL_Level_isEquivList_sound]) >>
  (* Both argument lists fit the same constructor telescope. *)
  ‘CL_Model_ConstType L env m phi’ by fs[CL_Model_Rules_RulesInputs_def] >>
  ‘?TCa. CL_Verify_denote m env phi 0
      (CL_Expr_instantiateLevelParams cvc.levelParams us' cvc.type) = SOME TCa /\
      CL_Semantics_WellDenoted L rho TCa /\
      L.Mem (CL_Semantics_interp L rho (m c (CL_Level_substFn phi cvc.levelParams us')))
        (CL_Semantics_interp L rho TCa)’ by
    (mp_tac (Q.SPECL [‘c’, ‘CL_ConstantInfo_ctorInfo cvc cnP cnF cT’]
       (MP (MP (Q.SPECL [‘env’, ‘phi’, ‘m’]
        (MP (Q.SPEC ‘L’ CL_Model_Rules_constTy_pkg) (ASSUME “CL_SetTheory L”)))
         (ASSUME “CL_Model_EnvModel L env m”)) (ASSUME “CL_Model_ConstType L env m phi”))) >>
     simp[CL_ConstantInfo_toConstantVal_def] >> disch_then (qspec_then ‘us'’ mp_tac) >> simp[] >> strip_tac >>
     qexists_tac ‘ta’ >> simp[]) >>
  ‘!x. MEM x (CL_Expr_getAppArgs wtb) ==> CL_Model_LeavesGr L env m phi d x rho’ by
    metis_tac[CL_Model_Rules_leavesGr_spine] >>
  mp_tac (Q.SPECL [‘d’, ‘Deltaa’, ‘TT’, ‘cvT’, ‘caps’, ‘us'’, ‘tbl’, ‘cvc’, ‘cnP’, ‘cnF’, ‘cT’,
       ‘CL_Expr_getAppArgs wtb’, ‘b’, ‘tsa’, ‘ba’]
      (MP (MP (MP (Q.SPECL [‘L’, ‘env’, ‘m’, ‘phi’] CL_Model_Rules_etaSide)
        (ASSUME “CL_SetTheory L”)) (ASSUME “CL_Model_EnvModel L env m”))
        (ASSUME “CL_Model_Rules_RulesInputs L env m phi”))) >>
  simp[] >> disch_then (Q.X_CHOOSE_THEN ‘ps’ (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qspec_then ‘rho’ mp_tac)))) >>
  fs[] >> disch_then strip_assume_tac >>
  ‘LENGTH (CL_Expr_getAppArgs a) = LENGTH asa /\
    LENGTH (CL_Expr_getAppArgs wtb) = LENGTH tsa /\
    LENGTH (CL_etaProjs TT b tbl.numFields) = LENGTH ps’ by
    metis_tac[CL_Verify_DenoteSpine_length] >>
  fs[CL_Model_Rules_DefEqListSem_def] >>
  ‘LENGTH (TAKE tbl.numParams asa) = LENGTH tsa /\ LENGTH (DROP tbl.numParams asa) = LENGTH ps’ by
    fs[LENGTH_TAKE_EQ] >>
  ‘LENGTH asa = LENGTH (tsa ++ ps)’ by
    (qpat_x_assum ‘LENGTH (TAKE _ (asa:CL_Term_Term list)) = LENGTH tsa’ mp_tac >>
     qpat_x_assum ‘LENGTH (DROP _ (asa:CL_Term_Term list)) = LENGTH ps’ mp_tac >>
     ‘LENGTH tsa = (tbl:CL_ProjTable).numParams’ by simp[] >>
     pop_assum mp_tac >>
     PURE_REWRITE_TAC [LENGTH_APPEND, LENGTH_TAKE_EQ, LENGTH_DROP] >>
     numLib.ARITH_TAC) >>
  ‘CL_Model_Rules_PiChain (LENGTH asa) TCa’ by
    (qpat_x_assum ‘CL_Model_TeleFit _ _ _ _ _’ mp_tac >>
     disch_then (mp_tac o MATCH_MP (MATCH_MP (SPEC_ALL CL_Model_Rules_piChain_of_teleFit)
       (ASSUME “CL_SetTheory L”))) >> simp[]) >>
  ‘fc = m c (CL_Level_substFn phi (cvT:CL_ConstantVal).levelParams us')’ by
    metis_tac[] >>
  ‘L.Mem (CL_Semantics_interp L rho fc) (CL_Semantics_interp L rho TCa)’ by
    metis_tac[] >>
  ‘?restA. CL_Model_TeleFitPA L rho TCa asa restA’ by
    (irule CL_Model_Rules_teleFitPA_of_graded_ne_pt >> fs[] >> qexists_tac ‘fc’ >>
     fs[]) >>
  ‘?ra. CL_Model_TeleFit L rho TCa (MAP (CL_Semantics_interp L rho) asa) ra’ by
    metis_tac[CL_Model_Rules_teleFit_of_teleFitPA] >>
  ‘(!x. MEM x asa ==> CL_Semantics_WellDenoted L rho x) /\
    (!x. MEM x tsa ==> CL_Semantics_WellDenoted L rho x)’ by
    metis_tac[CL_Model_Rules_hoist_spineV] >>
  ‘!x. MEM x (CL_Expr_getAppArgs a) ==> CL_Model_Rules_Frame d x /\
       CL_Model_CtxOkS L env m phi d Deltaa x’ by metis_tac[CL_Model_Rules_frame_spine] >>
  ‘!x. MEM x (CL_Expr_getAppArgs wtb) ==> CL_Model_Rules_Frame d x /\
       CL_Model_CtxOkS L env m phi d Deltaa x’ by metis_tac[CL_Model_Rules_frame_spine] >>
  ‘!x. MEM x (CL_Expr_getAppArgs a) ==> CL_Model_LeavesGr L env m phi d x rho’ by
    metis_tac[CL_Model_Rules_leavesGr_spine] >>
  (* Compare parameters and fields separately along that telescope. *)
  ‘MAP (CL_Semantics_interp L rho) asa = MAP (CL_Semantics_interp L rho) (tsa ++ ps)’ by
    (irule CL_Model_Rules_teleFit_eq_of_cond >>
     fs[] >> qexistsl_tac [‘L’, ‘TCa’, ‘ra’, ‘restC’, ‘rho’] >> fs[] >>
     qabbrev_tac ‘n = (tbl:CL_ProjTable).numParams’ >>
     ‘ZIP (MAP (CL_Semantics_interp L rho) asa, MAP (CL_Semantics_interp L rho) (tsa ++ ps)) =
      ZIP (MAP (CL_Semantics_interp L rho) (TAKE n asa), MAP (CL_Semantics_interp L rho) tsa) ++
      ZIP (MAP (CL_Semantics_interp L rho) (DROP n asa), MAP (CL_Semantics_interp L rho) ps)’ by
       (qspec_then ‘n’ (qspec_then ‘asa:CL_Term_Term list’ (fn th =>
          CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM th])))) TAKE_DROP >>
        PURE_REWRITE_TAC [MAP_APPEND] >> fs[GSYM rich_listTheory.ZIP_APPEND] >>
        simp[TAKE_APPEND1, DROP_APPEND1] >> fs[TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]) >>
     qpat_x_assum ‘ZIP _ = _’ (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [MAP_APPEND] th]) >>
     PURE_ONCE_REWRITE_TAC [MEM_APPEND] >> rpt gen_tac >> strip_tac
     >- (qpat_x_assum ‘!D xs ys. _ ==> _ ==> CL_Verify_DenoteSpine _ _ _ _ (TAKE _ _) xs ==> _’
          (qspecl_then [‘Deltaa’, ‘TAKE n asa’, ‘tsa’] mp_tac) >>
         impl_tac >- metis_tac[rich_listTheory.MEM_TAKE] >>
         impl_tac >- metis_tac[] >>
         impl_tac >- metis_tac[CL_Verify_DenoteSpine_take] >>
         impl_tac >- metis_tac[] >>
         disch_then (qspec_then ‘rho’ mp_tac) >> simp[] >>
         metis_tac[rich_listTheory.MEM_TAKE]) >>
     (qpat_x_assum ‘!D xs ys. _ ==> _ ==> CL_Verify_DenoteSpine _ _ _ _ (DROP _ _) xs ==> _’
       (qspecl_then [‘Deltaa’, ‘DROP n asa’, ‘ps’] mp_tac) >>
      impl_tac >- metis_tac[rich_listTheory.MEM_DROP_IMP] >>
      impl_tac >- metis_tac[] >>
      impl_tac >- metis_tac[CL_Verify_DenoteSpine_drop] >>
      impl_tac >- metis_tac[] >>
      disch_then (qspec_then ‘rho’ mp_tac) >> simp[] >>
      metis_tac[rich_listTheory.MEM_DROP_IMP])) >>
  fs[CL_Semantics_interp_mkAppN, GSYM rich_listTheory.FOLDL_MAP] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED
