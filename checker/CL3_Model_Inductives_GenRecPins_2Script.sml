Theory CL3_Model_Inductives_GenRecPins_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel
  CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Inductives_NestedRead CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CL_Verify_InferLemmas_1 CL_Verify_Denote_IndFrame_1 CL_Verify_InferLeaves_1
  CLT_Semantics_Tower_TowerKit CL_Verify_Denote_IndFrame_2 CL_Model_OpenedCtx_1 CL_Kernel_ExprOps_1
  CL_Model_Env_EnvModel_1 CLT_Verify_InferLeaves CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Model_Inductives_TargetOutSat_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Model_Inductives_BlockRecTyping_1 CL3_Model_Inductives_BlockRecTyping_2
  CL3_Model_Inductives_BlockRecTyping_3 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Model_Inductives_GenRecPins_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem major_sub_oel_mem:
  !i xs x. oEL i xs = SOME x ==> MEM x xs
Proof
  simp [oEL_EQ_EL, MEM_EL] >> metis_tac []
QED

Theorem major_sub_take:
  !i k xs. i < k ==> oEL i (TAKE k xs) = oEL i xs
Proof
  Induct_on `xs` >> simp [oEL_def] >>
  Cases_on `k` >> Cases_on `i` >> simp [oEL_def]
QED

Theorem major_sub_rev:
  !i (xs:'a list) d. i < LENGTH xs ==>
    oEL (LENGTH xs - 1 - i) (REVERSE xs) = SOME (CL_List_getD xs i d)
Proof
  rpt strip_tac >>
  `LENGTH xs - 1 - i < LENGTH xs` by decide_tac >>
  `PRE (LENGTH xs - (LENGTH xs - 1 - i)) = i` by decide_tac >>
  simp [oEL_THM, EL_REVERSE, CL_List_getD_def, CL_Option_getD_def]
QED

val major_finish_dom = first_assum (fn th =>
    MATCH_ACCEPT_TAC (MATCH_MP CL_inferTypeCore_forallE_dom' th));

Theorem major_sub_open_dom:
  !env fuel n e fs cc maj st.
    CL_openPisAtFvars (n + 1) e 0 = SOME (fs,cc) ==>
    oEL n fs = SOME maj ==>
    CL_inferTypeCore CL_CheckMode_verified F env fuel 0 e = CL_Except_ok st ==>
    ?t. CL_inferTypeCore CL_CheckMode_verified F env fuel n (CL_Expr_fvarTypeD maj) = CL_Except_ok t
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`n`,`1`,`e`,`0`,`fs`,`cc`] CL_Model_openPisAtFvars_split) >>
  simp [] >> disch_then (qx_choosel_then [`fa`,`fb`,`o0`] strip_assume_tac) >>
  `LENGTH fa = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  qpat_x_assum `CL_openPisAtFvars 1 o0 n = _` (assume_tac o ONCE_REWRITE_RULE [ONE]) >>
  Cases_on `o0` >> gvs [CL_openPisAtFvars_def] >>
  fs [oEL_THM, EL_APPEND_EQN, CL_Expr_fvarTypeD_def] >>
  qpat_x_assum `CL_Expr_fvar _ _ = maj` (SUBST_ALL_TAC o SYM) >>
  simp [CL_Expr_fvarTypeD_def] >> Cases_on `LENGTH fa`
  >- (gvs [CL_openPisAtFvars_def] >> major_finish_dom)
  >- (drule_all (SIMP_RULE bool_ss [GSYM ADD1, ADD_CLAUSES] CL_Model_inferTypeCore_openPis_body) >>
      disch_then strip_assume_tac >> fs [] >> major_finish_dom)
QED

Theorem major_sub_spine:
  !env fuel d dom x.
    (MEM x (CL_Expr_getAppArgs dom) \/ (?args. dom = CL_Expr_mkAppN x args)) ==>
    (?t. CL_inferTypeCore CL_CheckMode_verified F env fuel d dom = CL_Except_ok t) ==>
    CL_Expr_WScoped d dom ==> CL_Expr_looseBVarsBounded 0 dom ==>
    (?t. CL_inferTypeCore CL_CheckMode_verified F env fuel d x = CL_Except_ok t) /\
    CL_Expr_WScoped d x /\ CL_Expr_looseBVarsBounded 0 x /\
    (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves dom))
Proof
  rpt strip_tac
  >- (irule CL_inferTypeCore_mkAppN_args >>
      metis_tac [CL_Expr_mkAppN_getApp])
  >- metis_tac [CL_Model_wscoped_of_getAppArgs]
  >- metis_tac [CL_looseBVarsBounded_getAppArgs]
  >- metis_tac [CL_fvarLeaves_getAppArgs]
  >- metis_tac [CL_Model_inferTypeCore_mkAppN_fn_inv]
  >- metis_tac [CL_Model_WScoped_mkAppN_head]
  >- metis_tac [CL_Model_looseBVarsBounded_mkAppN_head]
  >- metis_tac [CL_Model_fvarLeaves_mkAppN_head']
QED

(* The T2 and T3 imports both expose this same expression operation. *)
Theorem major_sub_fvarTypeD:
  !e. CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e = CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
                 CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.storedMajorSub_ctx  Model_Inductives_GenRecPins.lean:180 *)
Theorem CL_Model_storedMajorSub_ctx:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j rs = SOME r ==>
          (!(psi:CL_Name -> num) (fvs:CL_Expr list) (concl:CL_Expr) (maj:CL_Expr).
             CL_openPisAtFvars (CL_BlockShape_majorIdxAt pp j + 1) (FST r).type 0 = SOME (fvs, concl) ==>
             oEL (CL_BlockShape_majorIdxAt pp j) fvs = SOME maj ==>
             (!(x:CL_Expr).
                MEM x (CL_Expr_getAppArgs (CL_Expr_fvarTypeD maj)) \/
                (?(args:CL_Expr list). CL_Expr_fvarTypeD maj = CL_Expr_mkAppN x args) ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves x) ==> FST l < CL_BlockShape_rulePrefixAt pp j) ==>
                (?(tx:CL_Expr).
                   CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_rulePrefixAt pp j) x =
                     CL_Except_ok tx) /\
                CL_Model_Rules_Frame (CL_BlockShape_rulePrefixAt pp j) x /\
                CL_Model_CtxOk L envC (FST mpC) psi (CL_BlockShape_rulePrefixAt pp j)
                  (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j))
                  x))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> 
  (* The checked recursor supplies the prefix bound and inference of its type. *)
  mp_tac (Q.SPECL [`CL_CheckMode_verified`,`FF`,`envC`,`pp`,`rs`] CL_recStageG_tyGen) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`j`,`r`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac >>
  qpat_x_assum `CL_RecTyGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY ASSUME_TAC o CONJUNCTS o REWRITE_RULE [CL_RecTyGen_def, CL_ConstChecked_def]) >>
  qpat_x_assum `?st u. CL_inferTypeCore _ _ _ _ 0 _ = CL_Except_ok st /\ _`
    strip_assume_tac >>
  `CL_Expr_WScoped 0 (FST r).type /\ CL_Expr_looseBVarsBounded 0 (FST r).type`
    by metis_tac [CL_Model_recStage_tyClosed] >>
  (* Read the recursor telescope and its denoted domains. *)
  mp_tac (Q.SPEC `L` CL_Model_recStage_tyPis) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`pp`,`rs`,`FF`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`j`,`r`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `psi` mp_tac) >>
  disch_then (qx_choosel_then [`fvs2`,`concl2`] strip_assume_tac) >>
  `fvs2 = fvs` by metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  `concl2 = concl` by metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  qpat_x_assum `fvs2 = fvs` SUBST_ALL_TAC >>
  qpat_x_assum `concl2 = concl` SUBST_ALL_TAC >>
  qabbrev_tac `mi = CL_BlockShape_majorIdxAt pp j` >>
  qabbrev_tac `rp = CL_BlockShape_rulePrefixAt pp j` >>
  qabbrev_tac `dom = CL_Expr_fvarTypeD maj` >>
  qabbrev_tac `rds = CL_Model_blockRecRdsAV (FST mpC) envC pp rs psi j` >>
  qabbrev_tac `cc = CL_Model_blockRecConclAV (FST mpC) envC pp rs psi j` >>
  `CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j = TAKE rp rds`
    by simp [CL_Model_blockRulePdomsAV_def, Abbr`rp`, Abbr`rds`] >>
  asm_rewrite_tac [] >>
  qabbrev_tac `pds = TAKE rp rds` >>
  `rp <= mi` by decide_tac >>
  `rp <= LENGTH rds` by decide_tac >>
  `LENGTH pds = rp` by (simp [Abbr`pds`, LENGTH_TAKE, MIN_DEF] >> decide_tac) >>
  (* Infer the major domain, then restrict to the chosen spine subterm. *)
  `?t. CL_inferTypeCore CL_CheckMode_verified F envC FF mi dom = CL_Except_ok t`
    by (unabbrev_all_tac >> metis_tac [major_sub_open_dom]) >>
  `CL_Expr_WScoped mi dom`
    by (fs [Abbr`dom`] >> metis_tac [CL_openPisAtFvars_typeWScoped, ADD_CLAUSES]) >>
  `!y. MEM y fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD y)`
    by metis_tac [CL_Verify_openPisAtFvars_bounded] >>
  `CL_Expr_looseBVarsBounded 0 dom`
    by (fs [Abbr`dom`] >> metis_tac [major_sub_oel_mem]) >>
  `(?t. CL_inferTypeCore CL_CheckMode_verified F envC FF mi x = CL_Except_ok t) /\
   CL_Expr_WScoped mi x /\ CL_Expr_looseBVarsBounded 0 x /\
   (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves dom))`
    by metis_tac [major_sub_spine] >>
  (* Each leaf occurs among the prefix openers. *)
  `!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs`
  by (rpt strip_tac >>
      `?ty. maj = CL_Expr_fvar mi ty`
        by metis_tac [CL_openPisAtFvars_index, ADD_CLAUSES] >>
      `MEM l (CL_Expr_fvarLeaves dom)` by metis_tac [] >>
      `MEM l (CL_Expr_fvarLeaves maj)`
        by gvs [Abbr`dom`, CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def] >>
      `CL_Expr_fvarLeaves (FST r).type = []`
        by metis_tac [CL_Model_fvarLeaves_nil_of_wscoped_zero] >>
      `MEM maj fvs` by metis_tac [major_sub_oel_mem] >>
      qpat_x_assum `CL_openPisAtFvars (mi + 1) _ 0 = SOME (fvs,concl)`
        (qspec_then `l` mp_tac o MATCH_MP CL_Verify_openPisAtFvars_leaves) >>
      impl_tac >- (disj2_tac >> qexists_tac `maj` >> simp []) >> simp []) >>
  `!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (TAKE rp fvs)`
  by (rpt strip_tac >>
      `?i. oEL i fvs = SOME (CL_Expr_fvar (FST l) (SND l))`
        by metis_tac [MEM_EL, oEL_EQ_EL] >>
      `i = FST l` by metis_tac [CL_openPisAtFvars_index, ADD_CLAUSES, CL_Expr_11] >>
      metis_tac [major_sub_take, major_sub_oel_mem]) >>
  `?cp. CL_openPisAtFvars rp (FST r).type 0 = SOME (TAKE rp fvs, cp)`
  by (`rp <= mi + 1` by decide_tac >> metis_tac [CL_openPisAtFvars_prefix]) >>
  `CL_Expr_WScoped rp x` by metis_tac [CL_WScoped_of_leaves_below] >>
  conj_tac
  >- (`CL_EnvWF envC` by fs [CL_Model_EnvModel_def] >>
      metis_tac [CL_inferTypeCore_depth_inv, CL_Expr_WScoped_to_wscopedB]) >>
  conj_tac
  >- (simp [CL_Model_Rules_Frame_def] >> irule CL_Model_leavesBounded_of_openers >>
      qexists_tac `TAKE rp fvs` >> conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `MEM _ (TAKE rp fvs)`
            (assume_tac o MATCH_MP rich_listTheory.MEM_TAKE) >>
          metis_tac [major_sub_fvarTypeD]) >>
      first_assum ACCEPT_TAC) >>
  (* Transfer grading to the reversed prefix context. *)
  `!i. i < rp ==> !rho. CL_Semantics_Sat L (REVERSE pds) rho ==>
    CL_Model_WellDenotedTy L (\j. rho (j + (rp - 1 - i) + 1))
      (CL_List_getD (REVERSE pds) (rp - 1 - i) CL_Term_instInhabitedTerm)`
  by (mp_tac (Q.SPEC `L` CL_Model_blockRuleHokDelta_of) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`rp`,`0`,`0`,`pds`,`[]`,`[]`]
        (mp_tac o SIMP_RULE (srw_ss()) [])) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac
      >- (qpat_x_assum `CL_SetTheory L`
            (mp_tac o MATCH_MP CL_Model_prefixDoms_graded_of_tower) >>
          disch_then (qspecl_then [`rds`,`cc`,`rp`] mp_tac) >>
          simp [Abbr`pds`] >> impl_tac >- metis_tac [] >> simp []) >>
      simp []) >>
  irule CL_Model_ctxOk_of_openers >> simp [] >> conj_tac
  >- metis_tac [CL_Model_EnvModel_acval_closed] >>
  qexistsl_tac [`(\i. CL_List_getD pds i CL_Term_instInhabitedTerm)`, `TAKE rp fvs`, `rp`] >>
  simp [] >> rpt conj_tac
  >- metis_tac [CL_openPisAtFvars_WScoped, ADD_CLAUSES]
  >- metis_tac [CL_openPisAtFvars_index, ADD_CLAUSES]
  >- (rpt gen_tac >> rename1 `oEL i (TAKE rp fvs) = SOME y ==> _` >> strip_tac >>
      `LENGTH (TAKE rp fvs) = rp` by metis_tac [CL_Verify_openPisAtFvars_length] >>
      `i < rp` by fs [oEL_EQ_EL] >>
      `oEL i fvs = SOME y` by metis_tac [oEL_TAKE_E] >>
      `?pd. oEL i rds = SOME pd /\ CL_Verify_denote (FST mpC) envC psi i (CL_Expr_fvarTypeD y) = SOME pd`
        by metis_tac [major_sub_fvarTypeD] >>
      fs [Abbr`pds`, CL_List_getD_def, major_sub_take, CL_Option_getD_def, major_sub_fvarTypeD])
  >- (rpt strip_tac >>
      `oEL (rp - 1 - i) (REVERSE pds) = SOME (CL_List_getD pds i CL_Term_instInhabitedTerm)`
        by (mp_tac (Q.ISPECL [`i:num`,`pds:CL_Term_Term list`,`CL_Term_instInhabitedTerm`] major_sub_rev) >> simp []) >>
      `CL_List_getD (REVERSE pds) (rp - 1 - i) CL_Term_instInhabitedTerm =
       CL_List_getD pds i CL_Term_instInhabitedTerm`
        by simp [CL_List_getD_def, CL_Option_getD_def] >>
      qpat_x_assum `!i. i < rp ==> !rho. CL_Semantics_Sat L (REVERSE pds) rho ==> _`
        (qspec_then `i` mp_tac) >> simp [])
  >- (rpt strip_tac >> mp_tac (Q.ISPECL [`i:num`,`pds:CL_Term_Term list`,`CL_Term_instInhabitedTerm`] major_sub_rev) >> simp [])
QED
