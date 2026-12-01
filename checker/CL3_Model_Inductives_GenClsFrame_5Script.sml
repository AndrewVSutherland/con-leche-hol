Theory CL3_Model_Inductives_GenClsFrame_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name
  CL_Verify_Denote_IndFrame_1 CL_Verify_Shift_1 CLT3_Kernel_Env CLT_Kernel_ExprOps CL_Verify_Denote_IndFrame_2
  CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Verify_Shift_2
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_Verify_InferLeaves
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20
  CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_23 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
  CL3_Model_Inductives_GenClsFrame_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality graded_oEL_snoc:
  oEL i (xs ++ [x]) =
    if i < LENGTH xs then oEL i xs else if i = LENGTH xs then SOME x else NONE
Proof
  rw [oEL_THM, EL_APPEND_EQN] >> fs []
QED

Triviality graded_frame_snoc:
  CL_Model_GradedFrame L env m psi d fr doms /\
  CL_Expr_WScoped d ty /\
  CL_Expr_looseBVarsBounded 0 ty /\
  CL_Verify_denote m env psi d ty = SOME w /\
  (!sigma ys. CL_Semantics_SpineFit L sigma doms ys ==>
      CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma) w) ==>
  CL_Model_GradedFrame L env m psi (SUC d) (fr ++ [CL_Expr_fvar d ty]) (doms ++ [w])
Proof
  simp_tac bool_ss [CL_Model_GradedFrame_def] >> strip_tac >>
  simp [LENGTH_APPEND] >> rpt conj_tac
  >- (rpt gen_tac >> Cases_on `i < d` >> Cases_on `i = d` >>
      simp [graded_oEL_snoc] >> metis_tac [])
  >- (rw [MEM_APPEND] >> fs [CL_Expr_WScoped_def] >>
      metis_tac [CL_Expr_WScoped_mono, LESS_EQ_SUC_REFL])
  >- (rw [MEM_APPEND] >> fs [CL_Expr_fvarTypeD_def])
  >- (rpt gen_tac >> Cases_on `i < d` >> Cases_on `i = d` >>
      simp [graded_oEL_snoc, CL_List_getD_def, CL_Expr_fvarTypeD_def, CL_Option_getD_def] >>
      rw [] >> fs [CL_List_getD_def, CL_Expr_fvarTypeD_def])
  >- (rpt gen_tac >> disch_tac >> Cases_on `l < d`
      >- (`l <= LENGTH doms` by decide_tac >>
          fs [TAKE_APPEND1, CL_Model_list_getD_append_left]) >>
      `l = d` by decide_tac >>
      gvs [TAKE_APPEND, graded_oEL_snoc, CL_List_getD_def, CL_Option_getD_def])
QED

Triviality graded_index_mem:
  oEL i xs = SOME x ==> MEM x xs
Proof
  metis_tac [oEL_EQ_EL, MEM_EL]
QED

Triviality graded_prefix_leaf:
  (!i x. oEL i zs = SOME x ==> ?ty. x = CL_Expr_fvar (D + i) ty) /\
  MEM (CL_Expr_fvar j ty) (fr ++ zs) /\ j < D + k ==>
  MEM (CL_Expr_fvar j ty) (fr ++ TAKE k zs)
Proof
  rw [MEM_APPEND] >> simp [] >>
  qpat_x_assum `MEM (CL_Expr_fvar j ty) zs`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `oEL n zs = SOME (CL_Expr_fvar j ty)` by simp [oEL_EQ_EL] >>
  `?t. CL_Expr_fvar j ty = CL_Expr_fvar (D + n) t` by metis_tac [] >>
  `n < k` by (fs [] >> decide_tac) >>
  simp [MEM_APPEND] >> disj2_tac >> simp [MEM_EL] >>
  qexists_tac `n` >> Cases_on `k <= LENGTH zs` >>
  simp [EL_TAKE, LENGTH_TAKE_EQ] >> metis_tac []
QED

(* Lean: ConLeche.Model.GradedFrame.extend  Model_Inductives_GenClsFrame.lean:278 *)
Theorem CL_Model_GradedFrame_extend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (D:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          CL_Model_GradedFrame L envC (FST mpC) psi D fr doms ==>
          (!(FF:num) (n:num) (T:CL_Expr) (body:CL_Expr) (t:CL_Expr) (zs:CL_Expr list).
             CL_openPisAtFvars n T D = SOME (zs, body) ==>
             CL_inferTypeCore CL_CheckMode_verified F envC FF D T = CL_Except_ok t ==>
             CL_Expr_WScoped D T ==>
             CL_Expr_looseBVarsBounded 0 T ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves T) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fr) ==>
             CL_Model_GradedFrame L envC (FST mpC) psi (D + n) (fr ++ zs)
               (doms ++ CL_Model_readOpenedDoms (FST mpC) envC psi D zs) /\
             (?(tb:CL_Expr). CL_inferTypeCore CL_CheckMode_verified F envC FF (D + n) body = CL_Except_ok tb) /\
             CL_Expr_WScoped (D + n) body /\
             CL_Expr_looseBVarsBounded 0 body /\
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves body) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (fr ++ zs)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  rename1 `CL_openPisAtFvars n src D = SOME (zs,body)` >>
  `LENGTH zs = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `!i x. oEL i zs = SOME x ==> ?ty. x = CL_Expr_fvar (D + i) ty`
    by metis_tac [CL_openPisAtFvars_index] >>
  `CL_Expr_WScoped (D + n) body`
    by metis_tac [CL_openPisAtFvars_WScoped] >>
  `CL_Expr_looseBVarsBounded 0 body /\
   (!x. MEM x zs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x))`
    by metis_tac [CL_Verify_openPisAtFvars_bounded] >>
  `!l. (MEM l (CL_Expr_fvarLeaves body) \/
        (?x. MEM x zs /\ MEM l (CL_Expr_fvarLeaves x))) ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) (fr ++ zs)`
    by (rpt gen_tac >> disch_tac >>
        drule_then (qspec_then `l` mp_tac) CL_Verify_openPisAtFvars_leaves >>
        simp [MEM_APPEND] >> metis_tac []) >>
  `!i x. oEL i zs = SOME x ==> CL_Expr_WScoped (D + i) (CL_Expr_fvarTypeD x)`
    by metis_tac [CL_openPisAtFvars_typeWScoped] >>
  `!i x. oEL i zs = SOME x ==>
          !l. MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
              MEM (CL_Expr_fvar (FST l) (SND l)) (fr ++ TAKE i zs)`
    by (rpt strip_tac >>
        `FST l < D + i` by metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped] >>
        `?ty. x = CL_Expr_fvar (D + i) ty` by metis_tac [] >>
        `MEM x zs` by metis_tac [graded_index_mem] >>
        `MEM l (CL_Expr_fvarLeaves x)` by
          (qpat_x_assum `x = CL_Expr_fvar _ _` SUBST_ALL_TAC >>
           fs [CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def]) >>
        `MEM (CL_Expr_fvar (FST l) (SND l)) (fr ++ zs)` by metis_tac [] >>
        irule graded_prefix_leaf >> simp [] >> qexists_tac `D` >> simp []) >>
  qabbrev_tac `rd = CL_Model_readOpenedDoms (FST mpC) envC psi D zs` >>
  `LENGTH rd = n` by simp [Abbr`rd`, CL_Model_readOpenedDoms_length_eq] >>
  `!k. k <= n ==>
       CL_Model_GradedFrame L envC (FST mpC) psi (D + k)
         (fr ++ TAKE k zs) (doms ++ TAKE k rd)`
    by (Induct >> simp [] >> disch_tac >>
        `k < n` by decide_tac >>
        `k <= n` by decide_tac >>
        `CL_Model_GradedFrame L envC (FST mpC) psi (D + k)
          (fr ++ TAKE k zs) (doms ++ TAKE k rd)` by simp [] >>
        qabbrev_tac `y = EL k zs` >>
        `oEL k zs = SOME y` by simp [oEL_EQ_EL, Abbr`y`] >>
        `?ty. y = CL_Expr_fvar (D + k) ty` by metis_tac [] >>
        `CL_Expr_WScoped (D + k) (CL_Expr_fvarTypeD y)` by metis_tac [] >>
        `CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD y)`
          by metis_tac [graded_index_mem] >>
        `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD y)) ==>
             MEM (CL_Expr_fvar (FST l) (SND l)) (fr ++ TAKE k zs)` by metis_tac [] >>
        `?tk u. CL_inferTypeCore CL_CheckMode_verified F envC FF (D + k)
                    (CL_Expr_fvarTypeD y) = CL_Except_ok tk /\
                CL_whnf CL_CheckMode_verified F envC FF (D + k) tk = CL_Except_ok (CL_Expr_sort u)`
          by metis_tac [CL_Model_inferTypeCore_openPis_dom_sort] >>
        `?w. CL_Verify_denote (FST mpC) envC psi (D + k) (CL_Expr_fvarTypeD y) = SOME w /\
             (!sigma ys. CL_Semantics_SpineFit L sigma (doms ++ TAKE k rd) ys ==>
                  CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma) w)`
          by metis_tac [CL_Model_GradedFrame_gradedTy] >>
        `k < LENGTH zs /\ k < LENGTH rd` by simp [] >>
        `EL k rd = w`
          by (qpat_x_assum `y = CL_Expr_fvar _ _` kall_tac >>
              simp [Abbr`rd`, CL_Model_readOpenedDoms_getElem] >>
              fs [Abbr`y`, CL_Option_getD_def]) >>
        simp [TAKE_SUC_BY_TAKE, SNOC_APPEND, ADD_CLAUSES, APPEND_ASSOC] >>
        `EL k zs = CL_Expr_fvar (D + k) ty` by fs [Abbr`y`] >>
        simp [] >> irule graded_frame_snoc >>
        fs [CL_Expr_fvarTypeD_def, Abbr`y`]) >>
  conj_tac
  >- (qpat_x_assum `!k. k <= n ==> _` (qspec_then `n` mp_tac) >>
      simp [TAKE_LENGTH_ID_rwt]) >>
  conj_tac
  >- (Cases_on `n`
      >- (fs [CL_openPisAtFvars_def] >> metis_tac []) >>
      fs [ADD1] >> metis_tac [CL_Model_inferTypeCore_openPis_body]) >>
  simp [] >> metis_tac []
QED
