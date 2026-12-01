Theory CL3_Model_Inductives_GenFrameTie_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CL_Verify_Denote_Inst_1 CL_Verify_Denote_ErasedEq_1
  CLT_Term_Subst CLT_Kernel_Env CLT_SetTheory_Core CLT3_Kernel_ExprOps CLT_Verify_Shift CL_Verify_Subst_1
  CLT_Verify_Denote CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_RecCheckScope_1 CL3_Verify_Inductives_RecCheckScope_2 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_TargetDefeqTie_1 CL3_Model_Inductives_TargetDefeqTie_2
  CL3_Model_Inductives_TargetDefeqTie_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readParams_lift  Model_Inductives_GenFrameTie.lean:66 *)
Theorem CL_Model_readParams_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
       (!(pfvs:CL_Expr list).
          (!(i:num) (x:CL_Expr). oEL i pfvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
          (!(x:CL_Expr). MEM x pfvs ==> CL_Expr_WScoped (LENGTH pfvs) x) ==>
          (!(a:CL_Expr).
             CL_Expr_fvarB a <= LENGTH pfvs ==>
             (!(xs:'V list).
                LENGTH pfvs <= LENGTH xs ==>
                (!(rho:num -> 'V).
                   OPTION_MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho))
                     (CL_Verify_denote acval env phi (LENGTH xs) a) =
                     OPTION_MAP (CL_Semantics_interp L (CL_Semantics_consList (TAKE (LENGTH pfvs) xs) rho))
                       (CL_Verify_denote acval env phi (LENGTH pfvs) a))))))
Proof
  rpt strip_tac >>
  `CL_Expr_fvarsBelow (LENGTH pfvs) a` by gvs[CL_Expr_fvarsBelow_iff, GSYM CL_Expr_fvarB_eq] >>
  `CL_Expr_ErasedEq (CL_targetCanonParams pfvs a) a` by metis_tac[CL_Model_canon_erasedEq] >>
  drule CL_Verify_denote_erasedEq >> disch_then (fn th => REWRITE_TAC [GSYM th]) >>
  `CL_Expr_WScoped (LENGTH pfvs) (CL_targetCanonParams pfvs a)` by metis_tac[CL_targetCanonParams_WScoped] >>
  qspecl_then [`env`, `phi`, `acval`] mp_tac CL_Verify_denote_lift >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`LENGTH pfvs`, `CL_targetCanonParams pfvs a`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `LENGTH xs` mp_tac) >> impl_tac >- simp[] >>
  disch_then SUBST1_TAC >>
  simp[OPTION_MAP_COMPOSE, combinTheory.o_DEF] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> gen_tac >>
  `xs = TAKE (LENGTH pfvs) xs ++ DROP (LENGTH pfvs) xs` by simp[TAKE_DROP] >>
  pop_assum (fn th => CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[CL_Semantics_consList_append] >>
  `LENGTH xs - LENGTH pfvs = LENGTH (DROP (LENGTH pfvs) xs)` by simp[] >>
  pop_assum SUBST1_TAC >>
  metis_tac[CL_Model_interp_liftN_consList]
QED
