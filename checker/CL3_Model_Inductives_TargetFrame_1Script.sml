Theory CL3_Model_Inductives_TargetFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Shift CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_CoreDefs
  CLT_Kernel_Name CLT_Prelude CL_Kernel_ExprOps_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Model_Inductives_BlockRuleRun_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Verify_Denote_IndFrame_1 CL3_Verify_Denote_IndFrame_2
  CL3_Model_Inductives_BlockRecRule_1 CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Model_Inductives_TargetIhSlot_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TgtDsOk  Model_Inductives_TargetFrame.lean:29 *)
Definition CL_Model_TgtDsOk_def:
  (CL_Model_TgtDsOk : CL_Env -> num -> CL_Expr list -> CL_Expr list -> bool) (envT:CL_Env) (rP:num)
    (fvsPref:CL_Expr list)
    (ds:CL_Expr list) <=>
    !(a:CL_Expr).
      MEM a ds ==>
      CL_Expr_WScoped rP a /\
      CL_Expr_looseBVarsBounded 0 a /\
      CL_Verify_ConstsBound envT a /\
      (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves a) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvsPref)
End

(* Lean: ConLeche.Model.targetFrame_facts  Model_Inductives_TargetFrame.lean:38 *)
Theorem CL_Model_targetFrame_facts:
  !(envT:CL_Env) (rP:num) (nF:num) (recTy:CL_Expr) (cty:CL_Expr) (crest:CL_Expr) (oP:CL_Expr) (cbody:CL_Expr) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (ds:CL_Expr list).
    CL_openPisAtFvars rP recTy 0 = SOME (fvsPref, oP) ==>
    CL_instPisWith ds cty = SOME crest ==>
    CL_Model_TgtDsOk envT rP fvsPref ds ==>
    CL_openPisAtFvars nF crest rP = SOME (fvsF, cbody) ==>
    ~CL_Expr_hasFvar recTy ==>
    CL_Expr_looseBVarsBounded 0 recTy ==>
    CL_Verify_ConstsBound envT recTy ==>
    ~CL_Expr_hasFvar cty ==>
    CL_Expr_looseBVarsBounded 0 cty ==>
    CL_Verify_ConstsBound envT cty ==>
    CL_Model_FvarList (rP + nF) (REVERSE (fvsPref ++ fvsF)) /\
    (!(x:CL_Expr). MEM x (fvsPref ++ fvsF) ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) /\
    (!(x:CL_Expr). MEM x (fvsPref ++ fvsF) ==> CL_Verify_ConstsBound envT x) /\
    (!(x:CL_Expr).
       MEM x (fvsPref ++ fvsF) ==>
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
          MEM (CL_Expr_fvar (FST l) (SND l)) (fvsPref ++ fvsF)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_instPisWith ds cty = _`
    mp_tac >>
  simp [CL_instPisWith_eq_instPisAt] >>
  Cases_on `CL_Expr_instPisAt ds cty` >> simp [] >>
  PairCases_on `x` >> simp [] >> disch_then (SUBST_ALL_TAC o SYM) >>
  fs [CL_Model_TgtDsOk_def] >>
  `CL_Expr_WScoped 0 recTy /\ CL_Expr_WScoped rP cty` by
    metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Model_FvarList rP (REVERSE fvsPref)` by
    (mp_tac (Q.SPECL [`0`, `rP`, `[]`, `recTy`, `fvsPref`, `oP`]
                    CL_Model_fvarList_of_open) >>
     simp [CL_Model_fvarList_nil]) >>
  `CL_Expr_WScoped rP crest` by
    (mp_tac (Q.SPECL [`rP`, `ds`, `cty`, `x0`, `crest`] CL_instPisAt_WScoped) >>
     simp [] >> metis_tac []) >>
  `CL_Expr_looseBVarsBounded 0 crest` by
    (mp_tac (Q.SPECL [`ds`, `cty`, `x0`, `crest`] CL_Verify_instPisAt_bounded) >>
     simp [] >> metis_tac []) >>
  `CL_Verify_ConstsBound envT crest` by
    (irule CL_Model_constsBound_instPisAt >> metis_tac []) >>
  `!l. MEM l (CL_Expr_fvarLeaves crest) ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) fvsPref` by
    (`CL_Expr_fvarLeaves cty = []` by
       metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
     mp_tac (Q.SPECL [`ds`, `cty`, `x0`, `crest`] CL_instPisAt_fvarLeaves) >>
     simp [] >> metis_tac []) >>
  rpt conj_tac
  >- (mp_tac (Q.SPECL [`rP`, `nF`, `REVERSE fvsPref`, `crest`, `fvsF`, `cbody`]
                       CL_Model_fvarList_of_open) >> simp [REVERSE_APPEND])
  >- (mp_tac (Q.SPECL [`rP`, `nF`, `0`, `recTy`, `crest`,
         `CL_Expr_sort CL_Level_zero`, `oP`, `cbody`, `CL_Expr_sort CL_Level_zero`,
         `fvsPref`, `fvsF`, `[]`] CL_Model_blockRuleHlbF_of) >>
      simp [CL_openPisAtFvars_def, CL_Expr_looseBVarsBounded_def])
  >- (mp_tac (Q.SPECL [`envT`, `rP`, `nF`, `0`, `recTy`, `crest`,
         `CL_Expr_sort CL_Level_zero`, `oP`, `cbody`, `CL_Expr_sort CL_Level_zero`,
         `fvsPref`, `fvsF`, `[]`] CL_Model_blockRuleHcbF_of) >>
      simp [CL_openPisAtFvars_def, CL_Verify_ConstsBound_def])
  >- (mp_tac (Q.SPECL [`rP`, `nF`, `0`, `recTy`, `crest`,
         `CL_Expr_sort CL_Level_zero`, `oP`, `cbody`, `CL_Expr_sort CL_Level_zero`,
         `fvsPref`, `fvsF`, `[]`] CL_Model_blockRuleHclF_of) >>
      simp [CL_openPisAtFvars_def, CL_Expr_fvarLeaves_def])
QED

(* Lean: ConLeche.Model.fvarList_ihs  Model_Inductives_TargetFrame.lean:84 *)
Theorem CL_Model_fvarList_ihs:
  !(B:num) (L:CL_Expr list).
    CL_Model_FvarList B L ==>
    (!(tys:CL_Expr list).
       (!(t:CL_Expr). MEM t tys ==> CL_Expr_WScoped B t) ==>
       CL_Model_FvarList (B + LENGTH tys) (REVERSE (CL_Model_ihFvarsAt B tys) ++ L))
Proof
  rpt strip_tac >>
  `!n. n <= LENGTH tys ==>
       CL_Model_FvarList (B + n)
         (REVERSE (MAP (\r. CL_Expr_fvar (B + r)
             (CL_List_getD tys r CL_instInhabitedExpr)) (COUNT_LIST n)) ++ L)` by
    (Induct >- simp [COUNT_LIST_SNOC] >>
     strip_tac >>
     `n < LENGTH tys` by decide_tac >>
     `n <= LENGTH tys` by decide_tac >>
     `MEM (EL n tys) tys` by simp [EL_MEM] >>
     `CL_Expr_WScoped (B + n) (CL_List_getD tys n CL_instInhabitedExpr)` by
       (simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
        irule CL_Expr_WScoped_mono >> qexists_tac `B` >> simp []) >>
     simp [COUNT_LIST_SNOC, MAP_SNOC, REVERSE_SNOC, ADD_CLAUSES] >>
     metis_tac [CL_Model_FvarList_cons, ADD1]) >>
  simp [CL_Model_ihFvarsAt_def]
QED
