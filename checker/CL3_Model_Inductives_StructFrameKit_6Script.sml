Theory CL3_Model_Inductives_StructFrameKit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_ExprOps
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_Univ CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_VClosed CLT_Verify_InferLeaves
  CLT_Verify_Shift CL_Semantics_Tower_TowerKit_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL_Semantics_Sat_1 CLT_SetTheory_Derive_TypeU CL_Model_OpenedCtx_1 CL_Verify_Denote_Shift_2
  CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_IndTele_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
  CL3_Model_Tiers_3 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Inductives_ClassGenSyntax_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality struct_frame_drop_step:
  !n xs (d:'a). n < LENGTH xs ==>
    DROP n xs = CL_List_getD xs n d :: DROP (SUC n) xs
Proof
  Induct >> Cases_on `xs` >>
  fs [DROP_def, oEL_def, CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.fieldsOkB_of_frame  Model_Inductives_StructFrameKit.lean:962 *)
Theorem CL_Model_fieldsOkB_of_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Gamma:CL_Term_Term list) (k:num) (nP:num) (nF:num).
       k = nP + nF ==>
       LENGTH Gamma = k ==>
       (!(i:num).
          i < k ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - i) Gamma) rho ==>
             CL_Model_WellDenotedTy L rho (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm))) ==>
       (!(j:num).
          j < nF ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             w <> 0 ==>
             L.Mem
               (CL_Semantics_interp L rho (CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm))
               (CL_SetTheory_univ L w))) ==>
       (!(j:num).
          j <= nF ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             CL_Semantics_FieldsOkB L w rho (CL_Model_fieldsFrom Gamma k nP nF j))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_then SUBST1_TAC >> ntac 3 disch_tac >>
  `!m j. nF - j = m ==> j <= nF ==> !rho.
     CL_Semantics_Sat L (DROP ((nP + nF) - (nP + j)) Gamma) rho ==>
     CL_Semantics_FieldsOkB L w rho (CL_Model_fieldsFrom Gamma (nP + nF) nP nF j)` suffices_by
    metis_tac [] >>
  Induct >-
    (rpt strip_tac >> `j = nF` by decide_tac >>
     gvs [CL_Model_fieldsFrom_def, COUNT_LIST_SNOC, CL_Semantics_FieldsOkB_def]) >>
  rpt strip_tac >>
  `j < nF` by decide_tac >>
  `nP + j < (nP + nF)` by decide_tac >>
  qpat_x_assum `j < nF` (fn hj =>
    PURE_ONCE_REWRITE_TAC [MATCH_MP
      (Q.SPECL [`Gamma`, `(nP + nF)`, `nP`, `nF`, `j`] CL_Model_fieldsFrom_succ) hj] >>
    assume_tac hj) >>
  PURE_REWRITE_TAC [CL_Semantics_FieldsOkB_def] >>
  `CL_Model_WellDenotedTy L rho (CL_List_getD Gamma ((nP + nF) - 1 - (nP + j)) CL_Term_instInhabitedTerm)` by
    metis_tac [] >>
  qpat_x_assum `CL_Model_WellDenotedTy _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_WellDenotedTy_def]) >>
  asm_rewrite_tac [] >> conj_tac >- metis_tac [] >>
  rpt strip_tac >>
  qpat_x_assum `!j. nF - j = m ==> _` (qspec_then `j + 1` mp_tac) >>
  impl_tac >- decide_tac >> impl_tac >- decide_tac >>
  disch_then (qspec_then `CL_Semantics_cons a rho` match_mp_tac) >>
  `DROP ((nP + nF) - (nP + (j + 1))) Gamma =
   CL_List_getD Gamma ((nP + nF) - 1 - (nP + j)) CL_Term_instInhabitedTerm ::
   DROP ((nP + nF) - (nP + j)) Gamma` by
    (`(nP + nF) - (nP + (j + 1)) = (nP + nF) - 1 - (nP + j) /\
      SUC ((nP + nF) - 1 - (nP + j)) = (nP + nF) - (nP + j) /\
      (nP + nF) - 1 - (nP + j) < LENGTH Gamma` by decide_tac >>
     metis_tac [struct_frame_drop_step]) >>
  asm_rewrite_tac [] >> irule CL_Semantics_Sat_cons >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.sat_of_spineFit  Model_Inductives_StructFrameKit.lean:1003 *)
Theorem CL_Model_sat_of_spineFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (ass:'V list) (Delta0:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_Sat L Delta0 rho ==>
       CL_Semantics_SpineFit L rho Ds ass ==>
       CL_Semantics_Sat L (REVERSE Ds ++ Delta0) (CL_Semantics_consList ass rho))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Ds` >>
  Cases_on `ass` >>
  PURE_REWRITE_TAC [REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [] >>
  irule CL_Semantics_Sat_cons >> simp []
QED

(* Lean: ConLeche.Model.spineFit_of_sat  Model_Inductives_StructFrameKit.lean:1018 *)
Theorem CL_Model_spineFit_of_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (Delta0:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_Sat L (REVERSE Ds ++ Delta0) rho ==>
       CL_Semantics_SpineFit L (\(j:num). rho (j + LENGTH Ds)) Ds
         (MAP rho (REVERSE (COUNT_LIST (LENGTH Ds)))))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Ds` >-
    simp [COUNT_LIST_GENLIST, CL_Semantics_SpineFit_def] >>
  PURE_REWRITE_TAC [REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
  simp [COUNT_LIST_SNOC, REVERSE_SNOC,
        CL_Semantics_SpineFit_def] >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (drule_all CL_Semantics_Sat_drop >>
      disch_then (qspec_then `LENGTH Ds` mp_tac) >>
      simp [DROP_APPEND1, DROP_LENGTH_TOO_LONG, Once CL_Semantics_Sat_def] >>
      disch_then (qspecl_then [`0`, `h`] mp_tac) >>
      simp [oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]) >>
  `CL_Semantics_cons (rho (LENGTH Ds)) (\j. rho (j + SUC (LENGTH Ds))) =
    (\j. rho (j + LENGTH Ds))` by
    (simp [FUN_EQ_THM] >> Cases >> simp [CL_Semantics_cons_def, ADD_CLAUSES]) >>
  qpat_x_assum `!Delta0 rho. _` (qspecl_then [`h::Delta0`, `rho`] mp_tac) >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.bvarsBelow_of_reading  Model_Inductives_StructFrameKit.lean:1074 *)
Theorem CL_Model_bvarsBelow_of_reading:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:num) (e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          (!(ea:CL_Term_Term). CL_Verify_denote m env phi d e = SOME ea ==> CL_Term_Term_bvarsBelow d ea)))
Proof
  rw [CL_Model_EnvModel_def] >> metis_tac [CL_Verify_denote_bvarsBelow]
QED
