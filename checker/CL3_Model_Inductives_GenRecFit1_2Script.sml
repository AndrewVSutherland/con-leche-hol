Theory CL3_Model_Inductives_GenRecFit1_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CL_Semantics_Interp_1 CL_Semantics_Sat_1
  CL_Model_OpenedCtx_1 CLT_Semantics_Sat CL_Verify_Shift_2 CLT_Kernel_ExprOps CL_Model_Env_EnvModel_1
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
  CL3_Model_Inductives_GenClsFrame_4 CL3_Model_Inductives_GenClsFrame_5 CL3_Model_Inductives_GenClsFrame_6
  CL3_Model_Inductives_GenClsFrame_7 CL3_Model_Inductives_GenClsFrame_8 CL3_Model_Inductives_GenClsFrame_9
  CL3_Model_Inductives_GenClsFrame_10 CL3_Model_Inductives_GenClsFrame_11 CL3_Model_Inductives_GenClsFrame_12
  CL3_Model_Inductives_GenClsFrame_13 CL3_Model_Inductives_GenClsFrame_14 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_GenRecFit1_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem graded_oEL_take:
  !i n (xs:'a list). i < n ==> oEL i (TAKE n xs) = oEL i xs
Proof
  rpt strip_tac >>
  ‘(i < LENGTH (TAKE n xs)) <=> i < LENGTH xs’ by
    (simp [LENGTH_TAKE_EQ] >> COND_CASES_TAC >> simp [] >> numLib.ARITH_TAC) >>
  simp [oEL_THM, EL_TAKE]
QED

(* Lean: ConLeche.Model.GradedFrame.take  Model_Inductives_GenRecFit1.lean:181 *)
Theorem CL_Model_GradedFrame_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (D:num) (k:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          CL_Model_GradedFrame L envC (FST mpC) psi (D + k) fr doms ==>
          CL_Model_GradedFrame L envC (FST mpC) psi D (TAKE D fr) (TAKE D doms)))
Proof
  PURE_REWRITE_TAC [CL_Model_GradedFrame_def] >>
  rpt (GEN_TAC ORELSE (DISCH_THEN STRIP_ASSUME_TAC)) >>
  ‘D <= D + k’ by numLib.ARITH_TAC >>
  ‘LENGTH (TAKE D fr) = D’ by (irule LENGTH_TAKE >> simp []) >>
  simp [] >>
  rpt conj_tac
  >- (rpt gen_tac >> disch_tac >>
      drule oEL_TAKE_E >>
      qpat_x_assum ‘!i x. _ ==> ?ty. _’ (qspecl_then [‘i’, ‘x’] ACCEPT_TAC))
  >- (rpt strip_tac >>
      ‘MEM x fr’ by (irule MEM_TAKE >> metis_tac []) >>
      ‘CL_Expr_WScoped (D + k) x’ by metis_tac [] >>
      qpat_x_assum ‘MEM x (TAKE D fr)’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 ‘i < LENGTH (TAKE D fr)’ >>
      ‘i < D’ by fs [] >>
      ‘oEL i (TAKE D fr) = SOME x’ by simp [oEL_EQ_EL] >>
      drule oEL_TAKE_E >> strip_tac >>
      ‘?ty. x = CL_Expr_fvar i ty’ by metis_tac [] >>
      qpat_x_assum ‘x = CL_Expr_fvar i _’ SUBST_ALL_TAC >>
      fs [CL_Expr_WScoped_def])
  >- (rpt strip_tac >> first_x_assum irule >> metis_tac [MEM_TAKE])
  >- (rpt strip_tac >>
      ‘i < D’ by fs [oEL_EQ_EL] >>
      drule oEL_TAKE_E >>
      simp [CLT_PreludeTheory.CL_List_getD_def, graded_oEL_take] >>
      metis_tac [CLT_PreludeTheory.CL_List_getD_def])
  >> rpt strip_tac >>
  ‘l < D + k /\ l <= D’ by (qpat_x_assum ‘l < D’ mp_tac >> numLib.ARITH_TAC) >>
  fs [TAKE_TAKE_T] >>
  qpat_x_assum ‘!l. l < D + k ==> _’ (qspec_then ‘l’ mp_tac) >>
  simp [CLT_PreludeTheory.CL_List_getD_def, graded_oEL_take] >>
  disch_then irule >> simp []
QED

(* Lean: ConLeche.Model.GradedFrame.ctxOk  Model_Inductives_GenRecFit1.lean:215 *)
Theorem CL_Model_GradedFrame_ctxOk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (D:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          CL_Model_GradedFrame L envC (FST mpC) psi D fr doms ==>
          (!(e:CL_Expr).
             CL_Expr_WScoped D e ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fr) ==>
             CL_Model_CtxOk L envC (FST mpC) psi D (REVERSE doms) e)))
Proof
  rpt strip_tac >>
  fs [CL_Model_GradedFrame_def] >>
  ‘!n p k. CL_Term_Term_liftN 1 (FST mpC n p) k = FST mpC n p’ by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  irule CL_Model_ctxOk_of_openers >> simp [] >>
  qexistsl_tac [‘\i. CL_List_getD doms i CL_Term_instInhabitedTerm’, ‘fr’, ‘D’] >>
  simp [] >> rpt conj_tac
  >- (rpt strip_tac >>
      ‘D - i <= D /\ D - (D - i) = i /\ D - (i + 1) + 1 = D - i’ by
        (qpat_x_assum ‘i < D’ mp_tac >> numLib.ARITH_TAC) >>
      ‘CL_Semantics_Sat L (REVERSE (TAKE i doms)) (\j. rho (j + (D - i)))’ by
        (drule_then drule CL_Semantics_Sat_drop >>
         disch_then (qspec_then ‘D - i’ mp_tac) >>
         simp [DROP_REVERSE, BUTLASTN_TAKE_UNCOND]) >>
      drule_then drule CL_Model_spineFit_frameIdx_of_sat >>
      disch_tac >>
      qpat_x_assum ‘!l. l < D ==> _’ (qspec_then ‘i’ mp_tac) >>
      simp [] >>
      disch_then (qspecl_then
        [‘CL_Semantics_shiftE (LENGTH (TAKE i doms)) 0 (\j. rho (j + (D - i)))’,
         ‘CL_Semantics_frameIdx (LENGTH (TAKE i doms)) (\j. rho (j + (D - i)))’]
        mp_tac) >>
      simp [CL_Semantics_consList_frameIdx, GSYM ADD_ASSOC])
  >- (rpt strip_tac >>
      ‘D - (i + 1) < D /\ PRE (D - (D - (i + 1))) = i’ by
        (qpat_x_assum ‘i < D’ mp_tac >> simp [PRE_SUB1] >> numLib.ARITH_TAC) >>
      fs [oEL_THM, EL_REVERSE, CLT_PreludeTheory.CL_List_getD_def,
          CLT_PreludeTheory.CL_Option_getD_def] >>
      simp [GSYM ADD1])
  >> metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped]
QED
