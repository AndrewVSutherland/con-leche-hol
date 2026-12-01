Theory CL_Model_Rules_GuardSound_2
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
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_Denote_TeleOpen_1 CL_Verify_InstLevels_1
  CL_Verify_InstList_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1
  CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_IndFrame_1
  CL_Verify_Denote_IndFrame_2 CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1
  CL_Verify_LooseBVar_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1
  CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3
  CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_Verify_ProjGuard_1 CL_Verify_ProjGuard_2
  CL_Verify_ProjGuard_3 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_OpenedCtx_1 CL_Model_OpenedCtx_2
  CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_GuardSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem guard_open_row_frame:
  CL_openPisAtFvars k e 0 = SOME (fvs,oo) /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
  oEL i fvs = SOME x ==>
  CL_Model_Rules_Frame i (CL_Expr_fvarTypeD x) /\
  (!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) fvs)
Proof
  strip_tac >>
  ‘MEM x fvs’ by (fs[oEL_EQ_EL] >> metis_tac[MEM_EL]) >>
  ‘?ty. x = CL_Expr_fvar i ty’ by metis_tac[CL_openPisAtFvars_index, ADD_CLAUSES] >>
  ‘CL_Expr_fvarLeaves e = []’ by metis_tac[CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by
    (rpt strip_tac >>
     ‘MEM l (CL_Expr_fvarLeaves x)’ by gvs[CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def] >>
     metis_tac[CL_Verify_openPisAtFvars_leaves, MEM]) >>
  ‘!y. MEM y fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD y)’ by
    metis_tac[CL_Verify_openPisAtFvars_bounded] >>
  ‘CL_Expr_WScoped i (CL_Expr_fvarTypeD x)’ by
    metis_tac[CL_openPisAtFvars_typeWScoped, CL_Expr_WScoped_of_not_hasFvar, ADD_CLAUSES] >>
  ‘CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)’ by metis_tac[] >>
  ‘CL_Expr_LeavesBounded (CL_Expr_fvarTypeD x)’ by
    (rw[CL_Expr_LeavesBounded_def] >>
     ‘MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by metis_tac[] >>
     qpat_x_assum ‘!y. MEM y fvs ==> CL_Expr_looseBVarsBounded _ _’
       (qspec_then ‘CL_Expr_fvar (FST l) (SND l)’ mp_tac) >>
     simp[CL_Expr_fvarTypeD_def]) >>
  simp[CL_Model_Rules_Frame_def]
QED

Theorem guard_take_domain:
  n <= LENGTH ds /\ i < n ==>
  CL_List_getD (TAKE n ds) i d = CL_List_getD ds i d
Proof
  strip_tac >> ‘i < LENGTH ds’ by decide_tac >>
  simp[CL_List_getD_def, oEL_THM, EL_TAKE, CL_Option_getD_def]
QED

Theorem guard_open_row_ctx:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_openPisAtFvars k e 0 = SOME (fvs,oo) /\ ~CL_Expr_hasFvar e /\
  k <= LENGTH ds /\
  (!i x. oEL i fvs = SOME x ==>
     ?p. oEL i (TAKE k ds) = SOME p /\
         CL_Verify_denote m env phi i (CL_Expr_fvarTypeD x) = SOME p) /\
  (!i. i < LENGTH ds ==> !rho. CL_Semantics_Sat L (REVERSE (TAKE i ds)) rho ==>
      CL_Model_WellDenotedTy L rho (CL_List_getD ds i CL_Term_instInhabitedTerm)) /\
  i < k /\ CL_Expr_WScoped i x /\
  (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
  CL_Model_CtxOk L env m phi i (REVERSE (TAKE i ds)) x
Proof
  strip_tac >>
  ‘LENGTH (TAKE k ds) = k’ by simp[] >>
  ‘LENGTH (REVERSE (TAKE k ds)) = k’ by simp[] >>
  ‘!j. j <= k ==> DROP (k - j) (REVERSE (TAKE k ds)) = REVERSE (TAKE j ds)’ by
    (rpt strip_tac >> simp[CL_Model_Rules_reverse_drop_eq, TAKE_TAKE_T]) >>
  ‘!j. j < k ==> CL_List_getD (REVERSE (TAKE k ds)) (k - 1 - j) CL_Term_instInhabitedTerm =
                   CL_List_getD ds j CL_Term_instInhabitedTerm’ by
    (rpt strip_tac >>
     ‘oEL j (TAKE k ds) = SOME (CL_List_getD (TAKE k ds) j CL_Term_instInhabitedTerm)’ by
       simp[oEL_THM, CL_List_getD_def, CL_Option_getD_def] >>
     metis_tac[guard_take_domain, CL_Model_getD_reverse_of_peel]) >>
  ‘!j y. oEL j fvs = SOME y ==>
     CL_Verify_denote m env phi j (CL_Expr_fvarTypeD y) =
       SOME (CL_List_getD (REVERSE (TAKE k ds)) (k - 1 - j) CL_Term_instInhabitedTerm)’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!i x. oEL i fvs = SOME x ==> _’ (drule_then strip_assume_tac) >>
     metis_tac[CL_Model_getD_reverse_of_peel, oEL_EQ_EL]) >>
  ‘!j. j < k ==> !rho. CL_Semantics_Sat L (DROP (k - j) (REVERSE (TAKE k ds))) rho ==>
      CL_Model_WellDenotedTy L rho
        (CL_List_getD (REVERSE (TAKE k ds)) (k - 1 - j) CL_Term_instInhabitedTerm)’ by
    (rpt strip_tac >> ‘j <= k /\ j < LENGTH ds’ by decide_tac >> gvs[] >> metis_tac[]) >>
  ‘i <= k’ by decide_tac >>
  ‘CL_Model_CtxOk L env m phi i (DROP (k - i) (REVERSE (TAKE k ds))) x’ suffices_by fs[] >>
  irule CL_Model_ctxOk_opened >> simp[] >> qexistsl_tac [‘e’, ‘fvs’, ‘oo’] >> simp[]
QED

Theorem guard_row_interp:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_InferSemIO L env m phi i e t /\
  CL_Model_Rules_RedSem L env m phi i t (CL_Expr_sort u) /\
  CL_Rules_Red env i t (CL_Expr_sort u) /\
  CL_Model_Rules_Frame i e /\ CL_Model_CtxOk L env m phi i delta e /\
  CL_Verify_denote m env phi i e = SOME ea /\ CL_Semantics_Sat L delta rho /\
  CL_Model_WellDenotedTy L rho ea ==>
  L.Mem (CL_Semantics_interp L rho ea) (CL_SetTheory_univ L (CL_Level_eval phi u))
Proof
  strip_tac >>
  ‘CL_Model_CtxOkS L env m phi i delta e’ by metis_tac[CL_Model_CtxOk_toS] >>
  ‘CL_Model_LeavesGr L env m phi i e rho’ by metis_tac[CL_Model_CtxOk_leavesGr] >>
  fs[CL_Model_Rules_InferSemIO_def, CL_Model_WellDenotedTy_def] >>
  qpat_x_assum ‘!Deltaa. CL_Model_CtxOkS _ _ _ _ _ Deltaa _ ==> _’
    (qspec_then ‘delta’ mp_tac) >> simp[] >> strip_tac >>
  ‘CL_Model_Rules_IORel L env m phi i t rho (CL_Semantics_interp L rho ea)’ by
    metis_tac[CL_Model_Rules_IORelN_def] >>
  ‘CL_Model_Rules_IOMem L env m phi i t rho (CL_Semantics_interp L rho ea)’ by
    (irule CL_Model_Rules_IORel_mem_of_red >> simp[] >> conj_tac
     >- metis_tac[CL_SetTheory_IsTy_ne_pt] >> qexists_tac ‘CL_Expr_sort u’ >>
     simp[CL_Expr_distinct]) >>
  ‘CL_Model_WellDenotedTy L rho ta /\
   L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)’ by
    metis_tac[CL_Model_Rules_IOMem_of_reading] >>
  ‘CL_Model_CtxOkS L env m phi i delta t’ by
    metis_tac[CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  ‘CL_Model_LeavesGr L env m phi i t rho’ by
    metis_tac[CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  fs[CL_Model_Rules_RedSem_def, CL_Model_WellDenotedTy_def] >>
  qpat_x_assum ‘!Deltaa. CL_Model_CtxOkS _ _ _ _ _ Deltaa _ ==> _’
    (qspec_then ‘delta’ mp_tac) >>
  simp[CL_Verify_denote_sort] >>
  metis_tac[CL_SetTheory_IsTy_ne_pt, CL_Semantics_interp_sort]
QED

(* Lean: ConLeche.Model.Rules.rowsAt_of_rows  Model_Rules_GuardSound.lean:58 *)
Theorem CL_Model_Rules_rowsAt_of_rows:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  !entry us rows cvC nP nF cT guardSort.
    CL_Env_findQ env (entry:CL_ProjEntry).ctor = SOME (CL_ConstantInfo_ctorInfo cvC nP nF cT) ==>
    LENGTH us = LENGTH (cvC:CL_ConstantVal).levelParams ==>
    CL_projGuardRows (CL_Env_findQ env) entry us = SOME rows ==>
    CL_Model_Rules_GuardRowsSem L env m phi guardSort rows ==>
    CL_Level_eval phi guardSort = 0 ==>
    CL_Model_RowsAt L env m phi entry us cvC 0
Proof
  REWRITE_TAC [CL_Model_RowsAt_def, CL_Model_TowerRowsAt_def] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  qabbrev_tac ‘e = CL_Expr_instantiateLevelParams (cvC:CL_ConstantVal).levelParams us (cvC:CL_ConstantVal).type’ >>
  qabbrev_tac ‘k = entry.numParams + entry.idx + 1’ >>
  qabbrev_tac ‘i = entry.numParams + j’ >>
  ‘k <= LENGTH ds /\ i < k /\ i < LENGTH ds’ by
    (fs[Abbr‘k’, Abbr‘i’] >> decide_tac) >>
  ‘~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e’ by
    ( ‘CL_EnvWF env’ by fs[CL_Model_EnvModel_def] >>
      ‘MEM (CL_ConstantInfo_ctorInfo cvC nP nF cT) env.consts’ by metis_tac[CL_Env_findQ_mem] >>
      ‘CL_ConstWF env (CL_ConstantInfo_ctorInfo cvC nP nF cT)’ by metis_tac[CL_EnvWF_def] >>
      fs[CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def, Abbr‘e’,
         CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams]) >>
  ‘?fvs oo. CL_openPisAtFvars k e 0 = SOME (fvs,oo) /\
      ?x. oEL i fvs = SOME x /\ MEM (i, CL_Expr_fvarTypeD x) rows’ by
    (qpat_x_assum ‘CL_projGuardRows _ _ _ = _’ mp_tac >>
     qpat_assum ‘Abbrev (e = _)’ (fn th =>
       simp[CL_projGuardRows_def, CL_ConstantInfo_toConstantVal_def,
            GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     Cases_on ‘CL_openPisAtFvars entry.numParams e 0’ >> simp[] >>
     PairCases_on ‘x’ >> fs[Abbr‘k’, Abbr‘i’, Abbr‘e’] >> disch_tac >>
     ‘j <= entry.idx’ by decide_tac >>
     mp_tac (Q.SPECL [‘(cvC:CL_ConstantVal).type’, ‘(cvC:CL_ConstantVal).levelParams’, ‘us’, ‘entry.numParams’,
                      ‘entry.idx’, ‘x1’, ‘x0’, ‘rows’] CL_projGuardRows_complete) >>
     simp[] >> metis_tac[]) >>
  ‘(!j y. oEL j fvs = SOME y ==> ?p. oEL j (TAKE k ds) = SOME p /\
        CL_Verify_denote m env phi j (CL_Expr_fvarTypeD y) = SOME p)’ by
    (mp_tac (Q.SPECL [‘m’, ‘env’, ‘phi’, ‘k’, ‘0’, ‘e’, ‘fvs’, ‘oo’,
                      ‘CL_Semantics_mkPisAV ds b’] CL_Model_denote_openPis) >>
     simp[CL_Model_stripPisAV_mkPisAV_take] >> metis_tac[]) >>
  ‘!j. j < LENGTH ds ==> !rho. CL_Semantics_Sat L (REVERSE (TAKE j ds)) rho ==>
      CL_Model_WellDenotedTy L rho (CL_List_getD ds j CL_Term_instInhabitedTerm)’ by
    (‘CL_Model_ConstType L env m phi’ by fs[CL_Model_Rules_RulesInputs_def] >>
     qpat_x_assum ‘CL_Model_ConstType L env m phi’ mp_tac >> simp[CL_Model_ConstType_def] >>
     disch_then (qspecl_then [‘0’, ‘entry.ctor’, ‘CL_ConstantInfo_ctorInfo cvC nP nF cT’, ‘us’] mp_tac) >>
     simp[CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
     ‘!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ds b)’ by
        (rpt strip_tac >> metis_tac[CL_Model_WellDenotedTy_def]) >>
     mp_tac (Q.SPECL [‘L’, ‘b’, ‘ds’, ‘[]’] CL_Model_mkPisAV_doms_graded) >> simp[]) >>
  ‘CL_Model_Rules_Frame i (CL_Expr_fvarTypeD x) /\
    (!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
         MEM (CL_Expr_fvar (FST l) (SND l)) fvs)’ by metis_tac[guard_open_row_frame] >>
  ‘CL_Model_CtxOk L env m phi i (REVERSE (TAKE i ds)) (CL_Expr_fvarTypeD x)’ by
    (irule guard_open_row_ctx >> fs[CL_Model_Rules_Frame_def] >> qexistsl_tac [‘e’, ‘fvs’, ‘k’, ‘oo’] >>
     fs[CL_Model_Rules_Frame_def]) >>
  ‘CL_Verify_denote m env phi i (CL_Expr_fvarTypeD x) =
       SOME (CL_List_getD ds i CL_Term_instInhabitedTerm)’ by
    (qpat_x_assum ‘!j y. oEL j fvs = SOME y ==> _’ (drule_then strip_assume_tac) >>
     ‘oEL i ds = SOME p’ by metis_tac[oEL_TAKE_E] >>
     simp[CL_List_getD_def, CL_Option_getD_def]) >>
  ‘CL_Model_WellDenotedTy L rho (CL_List_getD ds i CL_Term_instInhabitedTerm)’ by metis_tac[] >>
  qpat_x_assum ‘CL_Model_Rules_GuardRowsSem _ _ _ _ _ _’ mp_tac >>
  simp[CL_Model_Rules_GuardRowsSem_def] >>
  disch_then (qspec_then ‘(i, CL_Expr_fvarTypeD x)’ mp_tac) >> simp[] >> strip_tac >>
  ‘CL_Level_eval phi u = 0’ by metis_tac[CL_Level_zeroWhereZero_sound] >>
  ‘L.Mem (CL_Semantics_interp L rho (CL_List_getD ds i CL_Term_instInhabitedTerm))
         (CL_SetTheory_univ L (CL_Level_eval phi u))’ suffices_by fs[Abbr‘i’] >>
  irule guard_row_interp >> simp[] >>
  qexistsl_tac [‘REVERSE (TAKE i ds)’, ‘CL_Expr_fvarTypeD x’, ‘env’, ‘i’, ‘m’, ‘t’] >> simp[]
QED
