Theory CL_Model_OpenedCtx_1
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
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_Level_1 CL_Verify_Level_2
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_IndFrame_1
  CL_Verify_Denote_IndFrame_2 CL_Verify_EnvWF_1 CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1
  CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3
  CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_EnvPreds_1 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.cons_eta  Model_OpenedCtx.lean:32 *)
Theorem CL_Model_cons_eta:
  !rho : num -> 'V. CL_Semantics_cons (rho 0) (\j. rho (j + 1)) = rho
Proof
  rw[FUN_EQ_THM] >> Cases_on `x` >> simp[CL_Semantics_cons_def, ADD1]
QED

(* Lean: ConLeche.Model.Sat_cons_inv  Model_OpenedCtx.lean:36 *)
Theorem CL_Model_Sat_cons_inv:
  !L Delta A rho. CL_SetTheory L ==>
  CL_Semantics_Sat L (A :: Delta) rho ==>
  L.Mem (rho 0) (CL_Semantics_interp L (\j. rho (j + 1)) A) /\
  CL_Semantics_Sat L Delta (\j. rho (j + 1))
Proof
  rpt strip_tac
  >- (qpat_x_assum `CL_Semantics_Sat _ _ _` mp_tac >>
      simp[CL_Semantics_Sat_def] >> disch_then (qspecl_then [`0`,`A`] mp_tac) >>
      simp[oEL_def])
  >- metis_tac[CL_Semantics_Sat_tail]
QED

(* Lean: ConLeche.Model.stripPisAV_mkPisAV  Model_OpenedCtx.lean:42 *)
Theorem CL_Model_stripPisAV_mkPisAV:
  !pps b. CL_Semantics_stripPisAV (LENGTH pps) (CL_Semantics_mkPisAV pps b) = SOME (pps,b)
Proof
  Induct >> simp[CL_Semantics_mkPisAV_def, CL_Semantics_stripPisAV_def]
QED

(* Lean: ConLeche.Model.WellDenoted_pi_dom  Model_OpenedCtx.lean:50 *)
Theorem CL_Model_WellDenoted_pi_dom:
  !L rho A B. CL_SetTheory L ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) ==>
  CL_Semantics_WellDenoted L rho A
Proof
  simp[CL_Semantics_WellDenoted_pi]
QED

(* Lean: ConLeche.Model.WellDenoted_pi_body  Model_OpenedCtx.lean:55 *)
Theorem CL_Model_WellDenoted_pi_body:
  !L rho A B. CL_SetTheory L ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) ==>
  !x. L.Mem x (CL_Semantics_interp L rho A) ==>
  CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B
Proof
  simp[CL_Semantics_WellDenoted_pi]
QED

(* Lean: ConLeche.Model.ctxOk_of_openers  Model_OpenedCtx.lean:63 *)
Theorem CL_Model_ctxOk_of_openers:
  !L env m phi. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
  (!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi) ==>
  !k fvs Aa Deltaa. LENGTH Deltaa = k ==>
  (!i x. oEL i fvs = SOME x ==> ?ty. x = CL_Expr_fvar i ty) ==>
  (!x. MEM x fvs ==> CL_Expr_WScoped k x) ==>
  (!i x. oEL i fvs = SOME x ==>
     CL_Verify_denote m env phi i (CL_Expr_fvarTypeD x) = SOME (Aa i)) ==>
  !e n.
  (!l. MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
  (!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < n) ==>
  (!i. i < n ==> oEL (k - 1 - i) Deltaa = SOME (Aa i)) ==>
  (!i. i < n ==> !rho. CL_Semantics_Sat L Deltaa rho ==>
     CL_Model_WellDenotedTy L (\j. rho (j + (k - 1 - i) + 1)) (Aa i)) ==>
  CL_Model_CtxOk L env m phi k Deltaa e
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  PURE_REWRITE_TAC [CL_Model_CtxOk_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> PairCases_on `l` >> simp[] >> disch_tac >>
  `MEM (CL_Expr_fvar l0 l1) fvs` by metis_tac[pairTheory.FST,pairTheory.SND] >>
  `?i. oEL i fvs = SOME (CL_Expr_fvar l0 l1)` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  `i = l0` by metis_tac[CLT_Kernel_ExprTheory.CL_Expr_11] >>
  qpat_x_assum `i = l0` SUBST_ALL_TAC >>
  `l0 < k /\ CL_Expr_WScoped l0 l1` by
    (qpat_x_assum `!x. MEM x fvs ==> CL_Expr_WScoped k x`
      (qspec_then `CL_Expr_fvar l0 l1` mp_tac) >>
     simp[CL_Expr_WScoped_def]) >>
  `l0 < n` by metis_tac[pairTheory.FST] >>
  `CL_Expr_fvarsBelow l0 l1` by metis_tac[CL_Expr_WScoped_fvarsBelow] >>
  `CL_Verify_denote m env phi l0 l1 = SOME (Aa l0)` by
    metis_tac[CL_Expr_fvarTypeD_def] >>
  `l0 <= k` by decide_tac >>
  `CL_Verify_denote m env phi k l1 = SOME (CL_Term_Term_liftN (k - l0) (Aa l0) 0)` by
    (qspecl_then [`env`,`phi`,`m`] mp_tac CL_Verify_denote_lift >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`l0`,`l1`] mp_tac) >>
     simp[] >> disch_then (qspec_then `k` mp_tac) >> simp[]) >>
  simp[] >>
  fs[CL_Semantics_interp_liftN,CL_Model_WellDenotedTy_liftN,CL_Semantics_shiftE_def] >>
  rpt strip_tac >>
  qpat_x_assum `!i. i < n ==> !rho. _` (qspec_then `l0` mp_tac) >>
  simp[] >> disch_then (qspec_then `rho` mp_tac) >>
  `(\j. rho (j + (k - (l0 + 1)) + 1)) = (\j. rho (j + k - l0))` by
    (rw[FUN_EQ_THM] >> AP_TERM_TAC >> decide_tac) >> simp[]
QED

(* Lean: ConLeche.Model.denote_openPis  Model_OpenedCtx.lean:128 *)
Theorem CL_Model_denote_openPis:
  !acval env phi n d e fvs oo ea.
  CL_openPisAtFvars n e d = SOME (fvs,oo) ==>
  CL_Verify_denote acval env phi d e = SOME ea ==>
  ?pps b. CL_Semantics_stripPisAV n ea = SOME (pps,b) /\
    CL_Verify_denote acval env phi (d + n) oo = SOME b /\
    LENGTH pps = n /\
    (!i x. oEL i fvs = SOME x ==>
       ?p. oEL i pps = SOME p /\
           CL_Verify_denote acval env phi (d + i) (CL_Expr_fvarTypeD x) = SOME p)
Proof
  ntac 3 gen_tac >> Induct_on `n`
  >- (simp[CL_openPisAtFvars_def,CL_Semantics_stripPisAV_def,oEL_def] >>
      rpt strip_tac >> gvs[] >> qexistsl_tac [`[]`,`ea`] >> simp[oEL_def]) >>
  rpt gen_tac >> Cases_on `e` >> simp[CL_openPisAtFvars_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> PairCases_on `x` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`ta::pps`,`b`] >>
  simp[CL_Semantics_stripPisAV_def] >>
  conj_tac >- (`d + SUC n = d + 1 + n` by decide_tac >> ASM_REWRITE_TAC[]) >>
  gen_tac >> Cases_on `i`
  >- (rw[oEL_def] >> simp[CL_Expr_fvarTypeD_def]) >>
  simp[oEL_def] >>
  `!j. d + SUC j = d + 1 + j` by decide_tac >>
  PURE_ASM_REWRITE_TAC [] >> simp[]
QED

(* Lean: ConLeche.Model.stripPisAV_mkPisAV_take  Model_OpenedCtx.lean:183 *)
Theorem CL_Model_stripPisAV_mkPisAV_take:
  !n ds b. n <= LENGTH ds ==>
  CL_Semantics_stripPisAV n (CL_Semantics_mkPisAV ds b) =
    SOME (TAKE n ds, CL_Semantics_mkPisAV (DROP n ds) b)
Proof
  Induct >> simp[CL_Semantics_stripPisAV_def] >>
  Cases_on `ds` >> simp[CL_Semantics_mkPisAV_def, CL_Semantics_stripPisAV_def]
QED

(* Lean: ConLeche.Model.getD_reverse_of_peel  Model_OpenedCtx.lean:197 *)
Theorem CL_Model_getD_reverse_of_peel:
  !pps k. LENGTH pps = k ==> !i. i < k ==> !p. oEL i pps = SOME p ==>
  CL_List_getD (REVERSE pps) (k - 1 - i) CL_Term_instInhabitedTerm = p
Proof
  rpt strip_tac >> gvs[CL_List_getD_def,oEL_EQ_EL] >>
  `LENGTH pps - 1 - i < LENGTH pps` by decide_tac >>
  `PRE (LENGTH pps - (LENGTH pps - 1 - i)) = i` by decide_tac >>
  simp[oEL_THM,EL_REVERSE,CL_Option_getD_def,GSYM ADD1]
QED
