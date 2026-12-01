Theory CL_Model_OpenedCtx_2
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
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1 CL_Model_OpenedCtx_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem opened_oEL_TAKE[local]:
  !xs i j. i <= LENGTH xs /\ j < i ==> oEL j (TAKE i xs) = oEL j xs
Proof
  rw[oEL_THM, LENGTH_TAKE, EL_TAKE] >> decide_tac
QED

(* Lean: ConLeche.Model.ctxOk_opened  Model_OpenedCtx.lean:207 *)
Theorem CL_Model_ctxOk_opened:
  !L env m phi k e fvs oo. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
  CL_openPisAtFvars k e 0 = SOME (fvs,oo) ==>
  ~CL_Expr_hasFvar e ==>
  !Gamma. LENGTH Gamma = k ==>
  (!i x. oEL i fvs = SOME x ==>
     CL_Verify_denote m env phi i (CL_Expr_fvarTypeD x) =
       SOME (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm)) ==>
  (!i. i < k ==> !rho. CL_Semantics_Sat L (DROP (k - i) Gamma) rho ==>
     CL_Model_WellDenotedTy L rho (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm)) ==>
  !i. i <= k ==> !x. CL_Expr_WScoped i x ==>
  (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
  CL_Model_CtxOk L env m phi i (DROP (k - i) Gamma) x
Proof
  rpt strip_tac >>
  ‘LENGTH fvs = k’ by metis_tac[CL_Verify_openPisAtFvars_length] >>
  ‘!j y. oEL j fvs = SOME y ==> ?ty. y = CL_Expr_fvar j ty’ by
    (mp_tac (Q.SPECL [‘k’, ‘e’, ‘0’, ‘fvs’, ‘oo’] CL_openPisAtFvars_index) >> simp[]) >>
  ‘CL_Expr_WScoped 0 e’ by metis_tac[CL_Expr_WScoped_of_not_hasFvar] >>
  ‘!y. MEM y fvs ==> CL_Expr_WScoped k y’ by
    (mp_tac (Q.SPECL [‘k’, ‘e’, ‘0’, ‘fvs’, ‘oo’] CL_openPisAtFvars_WScoped) >> simp[]) >>
  ‘!l. MEM l (CL_Expr_fvarLeaves x) ==> FST l < i’ by
    metis_tac[CL_Expr_fvarLeaves_lt_of_wscoped] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves x) ==>
       oEL (FST l) fvs = SOME (CL_Expr_fvar (FST l) (SND l))’ by
    (rpt strip_tac >>
     ‘MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by res_tac >>
     ‘?p. oEL p fvs = SOME (CL_Expr_fvar (FST l) (SND l))’ by
       metis_tac[MEM_EL, oEL_EQ_EL] >>
     ‘?ty. CL_Expr_fvar (FST l) (SND l) = CL_Expr_fvar p ty’ by metis_tac[] >>
     fs[]) >>
  ‘LENGTH (TAKE i fvs) = i’ by simp[LENGTH_TAKE] >>
  ‘!j y. oEL j (TAKE i fvs) = SOME y ==> j < i /\ oEL j fvs = SOME y’ by
    (rpt gen_tac >> disch_tac >>
     conj_tac >- fs[oEL_EQ_EL] >> metis_tac[oEL_TAKE_E]) >>
  ‘!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi’ by
    metis_tac[CL_Model_EnvModel_acval_closed] >>
  ‘LENGTH (DROP (k - i) Gamma) = i’ by (simp[LENGTH_DROP] >> decide_tac) >>
  ‘!j y. oEL j (TAKE i fvs) = SOME y ==> ?ty. y = CL_Expr_fvar j ty’ by
    metis_tac[] >>
  ‘!y. MEM y (TAKE i fvs) ==> CL_Expr_WScoped i y’ by
    (gen_tac >> rename1 ‘CL_Expr_WScoped i y’ >>
     disch_tac >>
     ‘?j. oEL j (TAKE i fvs) = SOME y’ by metis_tac[MEM_EL, oEL_EQ_EL] >>
     ‘j < i /\ oEL j fvs = SOME y’ by metis_tac[] >>
     ‘?ty. y = CL_Expr_fvar j ty’ by metis_tac[] >>
     ‘MEM y fvs’ by metis_tac[MEM_EL, oEL_EQ_EL] >>
     ‘CL_Expr_WScoped k y’ by metis_tac[] >>
     qpat_x_assum ‘y = CL_Expr_fvar j ty’ SUBST_ALL_TAC >>
     fs[CL_Expr_WScoped_def]) >>
  ‘!j y. oEL j (TAKE i fvs) = SOME y ==>
      CL_Verify_denote m env phi j (CL_Expr_fvarTypeD y) =
      SOME (CL_List_getD Gamma (k - 1 - j) CL_Term_instInhabitedTerm)’ by
    metis_tac[] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (TAKE i fvs)’ by
    (rpt strip_tac >>
     ‘FST l < i’ by res_tac >>
     ‘oEL (FST l) (TAKE i fvs) = SOME (CL_Expr_fvar (FST l) (SND l))’ by
       (simp[opened_oEL_TAKE] >> res_tac) >>
     metis_tac[MEM_EL, oEL_EQ_EL]) >>
  ‘!j. j < i ==> oEL (i - 1 - j) (DROP (k - i) Gamma) =
      SOME (CL_List_getD Gamma (k - 1 - j) CL_Term_instInhabitedTerm)’ by
    (rpt strip_tac >>
     ‘k - i + (i - 1 - j) = k - 1 - j’ by decide_tac >>
     ‘k - 1 - j < LENGTH Gamma’ by decide_tac >>
     simp[oEL_DROP, CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
  ‘!j. j < i ==> !rho. CL_Semantics_Sat L (DROP (k - i) Gamma) rho ==>
      CL_Model_WellDenotedTy L (\u. rho (u + (i - 1 - j) + 1))
        (CL_List_getD Gamma (k - 1 - j) CL_Term_instInhabitedTerm)’ by
    (rpt strip_tac >>
     ‘CL_Semantics_Sat L (DROP (i - j) (DROP (k - i) Gamma))
        (\u. rho (u + (i - j)))’ by metis_tac[CL_Semantics_Sat_drop] >>
     ‘i - j + (k - i) = k - j’ by decide_tac >>
     ‘(\u. rho (u + (i - 1 - j) + 1)) = (\u. rho (u + (i - j)))’ by
       (simp[FUN_EQ_THM] >> gen_tac >> AP_TERM_TAC >> decide_tac) >>
     ‘j < k’ by decide_tac >>
     fs[DROP_DROP_T] >> metis_tac[]) >>
  qspecl_then [‘L’, ‘env’, ‘m’, ‘phi’]
    (qspecl_then [‘i’, ‘TAKE i fvs’,
                  ‘\j. CL_List_getD Gamma (k - 1 - j) CL_Term_instInhabitedTerm’,
                  ‘DROP (k - i) Gamma’]
      (qspecl_then [‘x’, ‘i’] (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o DISCH_ALL) o UNDISCH o UNDISCH o UNDISCH o UNDISCH)
      o UNDISCH o UNDISCH o UNDISCH) CL_Model_ctxOk_of_openers >>
  PURE_ASM_REWRITE_TAC [IMP_CLAUSES, FORALL_SIMP, REFL_CLAUSE]
QED

(* Lean: ConLeche.Model.mkPisAV_doms_graded  Model_OpenedCtx.lean:286 *)
Theorem CL_Model_mkPisAV_doms_graded:
  !L b ds Delta0. CL_SetTheory L ==>
  (!rho. CL_Semantics_Sat L Delta0 rho ==>
     CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ds b)) ==>
  !i. i < LENGTH ds ==> !rho.
  CL_Semantics_Sat L (REVERSE (TAKE i ds) ++ Delta0) rho ==>
  CL_Model_WellDenotedTy L rho (CL_List_getD ds i CL_Term_instInhabitedTerm)
Proof
  gen_tac >> gen_tac >> Induct >> simp[] >>
  rpt gen_tac >> disch_tac >> disch_tac >> Cases
  >- (simp[TAKE_def, CL_List_getD_def, oEL_def, CL_Option_getD_def] >>
      rpt strip_tac >>
      qpat_x_assum ‘!rho. CL_Semantics_Sat L Delta0 rho ==> _’
        (qspec_then ‘rho’ mp_tac) >>
      simp[CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi,
           CL_Model_WellDenotedTy_def]) >>
  PURE_REWRITE_TAC [TAKE_def, REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >> simp[] >>
  rpt strip_tac >>
  ‘!r. CL_Semantics_Sat L (h::Delta0) r ==>
       CL_Semantics_WellDenoted L r (CL_Semantics_mkPisAV ds b)’ by
    (rpt strip_tac >>
     ‘CL_Semantics_Sat L Delta0 (\j. r (j + 1))’ by metis_tac[CL_Semantics_Sat_tail] >>
     ‘L.Mem (r 0) (CL_Semantics_interp L (\j. r (j + 1)) h)’ by
       (qpat_x_assum ‘CL_Semantics_Sat L (h::Delta0) r’
          (mp_tac o Q.SPECL [‘0’, ‘h’] o REWRITE_RULE [CL_Semantics_Sat_def]) >>
        simp[oEL_def]) >>
     ‘CL_Semantics_cons (r 0) (\j. r (j + 1)) = r’ by
       (simp[FUN_EQ_THM] >> Cases >> simp[CL_Semantics_cons_def, ADD1]) >>
     qpat_x_assum ‘!rho. CL_Semantics_Sat L Delta0 rho ==> _’
       (qspec_then ‘\j. r (j + 1)’ mp_tac) >>
     simp[CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi] >>
     metis_tac[]) >>
  qpat_x_assum ‘!Delta0. CL_SetTheory L ==> _’ (qspec_then ‘h::Delta0’ mp_tac) >>
  simp[CL_List_getD_def, oEL_def] >>
  disch_then (qspec_then ‘n’ mp_tac) >> simp[] >>
  disch_then (qspec_then ‘rho’ mp_tac) >>
  qpat_x_assum ‘CL_Semantics_Sat L _ rho’ mp_tac >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, listTheory.APPEND, APPEND_NIL] >>
  metis_tac[]
QED
