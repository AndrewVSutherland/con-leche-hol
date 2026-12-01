Theory CL3_Model_Inductives_ContWalk_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude
  CL_Verify_EnvWF_1 CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CLT_Model_Rules_Inputs CLT_Term_Syntax
  CL_Model_CtxOkKit_1 CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Rules_Rel
  CL_Verify_InstLevels_1 CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Model_Currency CLT_Verify_Shift CLT_Model_Rules_Motive CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL_Semantics_Interp_1
  CL_Semantics_WellDenoted_1 CL_Verify_Denote_1 CL_Verify_Denote_Inst_1 CLT_Term_Subst CL_Model_Env_EnvModel_1
  CL_Verify_Denote_Lemmas_1 CLT_SetTheory_Derive_Pt CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Reading_SubstFvars_1
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Model_Env_Laws_1 CL3_Model_Env_CanonCrest_1
  CL3_Model_Env_CanonCrest_2 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_ContSubst_1
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem contwalk_getD_mem[local]:
  !xs i (d:'a). i < LENGTH xs ==> MEM (CL_List_getD xs i d) xs
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM]
QED

Theorem contwalk_idxOf_lt[local]:
  !(xs:'a list) x. MEM x xs ==> CL_List_idxOf x xs < LENGTH xs
Proof
  Induct >> rw [CL_List_idxOf_def] >> gvs [] >> res_tac >> decide_tac
QED

Theorem contwalk_denote_getD_lift[local]:
  !L env m phi hi ds dsa q n.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Verify_DenoteSpine m env phi hi ds dsa /\
    (!x. MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) /\
    q < LENGTH ds ==>
    CL_Verify_denote m env phi (hi + n) (CL_List_getD ds q CL_instInhabitedExpr) =
      SOME (CL_Term_Term_liftN n (CL_List_getD dsa q CL_Term_instInhabitedTerm) 0)
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `!a psi k. CL_Term_Term_liftN 1 (m a psi) k = m a psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `CL_Expr_WScoped hi (CL_List_getD ds q CL_instInhabitedExpr)` by
    metis_tac [contwalk_getD_mem] >>
  `CL_Verify_denote m env phi hi (CL_List_getD ds q CL_instInhabitedExpr) =
    SOME (CL_List_getD dsa q CL_Term_instInhabitedTerm)` by
    metis_tac [CL_Verify_DenoteSpine_getD] >>
  mp_tac (Q.SPECL [`env`, `phi`, `m`] CL_Verify_denote_lift) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`hi`, `CL_List_getD ds q CL_instInhabitedExpr`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `hi + n` mp_tac) >> simp []
QED

Theorem contwalk_grpS_member[local]:
  !(D:'V CL_Model_LfpDatum) grp hi ds q.
    (!c. MEM c (MAP FST grp) <=> MEM c D.names) /\
    LENGTH D.names = D.k /\ LENGTH ds <= q /\ q - LENGTH ds < D.k ==>
    ?i. i < LENGTH grp /\ FST (EL i grp) = CL_Model_LfpDatum_member D (q - LENGTH ds) /\
        CL_Model_grpS D hi grp ds q = CL_Expr_fvar (hi + i) (SND (EL i grp))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `MEM (CL_Model_LfpDatum_member D (q - LENGTH ds)) D.names` by
    (simp [CL_Model_LfpDatum_member_def] >> metis_tac [contwalk_getD_mem]) >>
  `MEM (CL_Model_LfpDatum_member D (q - LENGTH ds)) (MAP FST grp)` by simp [] >>
  drule contwalk_idxOf_lt >> simp [] >> strip_tac >>
  `?i. FST (EL i grp) = CL_Model_LfpDatum_member D (q - LENGTH ds) /\
       CL_List_idxOf (CL_Model_LfpDatum_member D (q - LENGTH ds)) (MAP FST grp) = i /\
       CL_List_getD (CL_grpHoles hi grp) i CL_instInhabitedExpr =
         CL_Expr_fvar (hi + i) (SND (EL i grp))` by
    metis_tac [SIMP_RULE (srw_ss()) [ETA_THM] CL_Model_grpHoles_member] >>
  qexists_tac `i` >> simp [CL_Model_grpS_def, ETA_THM, NOT_LESS]
QED

(* Lean: ConLeche.Model.grp_typeT  Model_Inductives_ContWalk.lean:252 *)
Theorem CL_Model_grp_typeT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             ALL_DISTINCT lps ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpTy L env mp D hi us ds grp ==>
                         (!(p:CL_Name # CL_Expr).
                            MEM p grp ==>
                            CL_Expr_WScoped hi (SND p) /\
                            CL_Expr_looseBVarsBounded 0 (SND p) /\
                            (!(l:num # CL_Expr).
                               MEM l (CL_Expr_fvarLeaves (SND p)) ==>
                               (?(x:CL_Expr). MEM x ds /\ MEM l (CL_Expr_fvarLeaves x))) /\
                            (?(mm:num).
                               mm < D.k /\
                               FST p = CL_Model_LfpDatum_member D mm /\
                               (?(ab:CL_Term_Term list) (u:num).
                                  LENGTH ab =
                                    LENGTH
                                      (D.pars mm (CL_Level_substFn phi lps us) ++
                                         D.ids mm (CL_Level_substFn phi lps us)) /\
                                  (!(rho:num -> 'V).
                                     CL_Model_WellDenotedTy L rho
                                       (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) /\
                                  CL_Verify_denote (FST mp) env phi hi (SND p) =
                                    SOME
                                      (CL_Semantics_mkPisAV
                                         (CL_Term_Term_substTele
                                            (CL_Model_substTau (LENGTH ds) hi
                                               (\(i:num). CL_List_getD dsa i CL_Term_instInhabitedTerm))
                                            0
                                            (DROP (LENGTH ds) ab))
                                         (CL_Term_Term_sort u)) /\
                                  (CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                                   (!(Deltaa:CL_Term_Term list).
                                      LENGTH Deltaa = hi ==>
                                      (!(x:CL_Expr).
                                         MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltaa x) ==>
                                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                                      (!(rho:num -> 'V).
                                         CL_Semantics_Sat L Deltaa rho ==>
                                         CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                                           (TAKE (LENGTH ds) ab)
                                           (MAP (CL_Semantics_interp L rho) dsa) /\
                                         (!(a:CL_Term_Term). MEM a dsa ==> CL_Semantics_WellDenoted L rho a)))) /\
                                  (!(rho:num -> 'V).
                                     CL_Semantics_SpineFit L (\(j:num). rho (j + hi)) (TAKE (LENGTH ds) ab)
                                       (MAP (CL_Semantics_interp L rho) dsa) ==>
                                     CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                                       (D.pars mm (CL_Level_substFn phi lps us))
                                       (MAP (CL_Semantics_interp L rho) dsa) ==>
                                     CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                                       (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u)) =
                                       CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                                         (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                                            (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us))))) /\
                                  (!(rho:num -> 'V).
                                     L.Mem
                                       (CL_Semantics_interp L rho
                                          (FST mp (FST p) (CL_Level_substFn phi lps us)))
                                       (CL_Semantics_interp L rho
                                          (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))))))))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qpat_x_assum `CL_Model_GrpTy _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_GrpTy_def]) >>
  qpat_x_assum `!p. MEM p grp ==> _` (qspec_then `p` mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!mm. mm < D.k ==> ?cv caps. _` (qspec_then `mm` mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  `CL_Model_LfpClause L (FST mp) D` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     strip_tac >> first_x_assum (drule_then (strip_assume_tac)) >> simp []) >>
  `LENGTH (D.pars mm (CL_Level_substFn phi cv.levelParams us)) = LENGTH ds` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     strip_tac >> metis_tac []) >>
  `~CL_Expr_hasFvar ty /\ CL_Expr_looseBVarsBounded 0 ty` by fs [CL_Model_FormerRead_def] >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cv.levelParams us ty) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams cv.levelParams us ty)` by
    simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  `CL_Expr_WScoped hi (SND p)` by
    metis_tac [CL_wscoped_instPisWith, CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Expr_looseBVarsBounded 0 (SND p)` by metis_tac [CL_looseBVarsBounded_instPisWith] >>
  simp [] >> conj_tac
  >- (rpt strip_tac >>
      `CL_Expr_fvarLeaves (CL_Expr_instantiateLevelParams cv.levelParams us ty) = []` by
        metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
      drule_all CL_fvarLeaves_instPisWith >> simp []) >>
  mp_tac (Q.SPECL [`env`,`phi`,`mp`] (MP (Q.SPEC `L` CL_Model_runHoleTy_read) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  (impl_tac >- simp []) >> disch_then (qspecl_then [`D`,`mm`,`ty`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`cv.levelParams`,`hi`,`us`,`ds`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `dsa` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `SND p` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `mm` >> simp [] >> qexistsl_tac [`ab`,`u`] >>
  simp [] >> conj_tac
  >- (rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
      mp_tac (Q.SPECL [`env`,`phi`,`mp`] (MP (Q.SPEC `L` CL_Model_keyRunFit)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
      (impl_tac >- simp []) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `ty` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`cv.levelParams`,`us`,`hi`,`ds`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`ab`,`u`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      (impl_tac >- fs [CL_Model_WellDenotedTy_def]) >>
      (impl_tac >- (fs [LENGTH_APPEND] >> decide_tac)) >>
      disch_then (qspec_then `Deltaa` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      (impl_tac >- (rw [CL_Model_Rules_Frame_def] >>
        metis_tac [CL_Model_CtxOkP_toCtxOk, CL_Model_CtxOk_toS])) >>
      disch_then (qspec_then `dsa` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `rho` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      (impl_tac >- metis_tac [CL_Model_CtxOkP_toCtxOk, CL_Model_CtxOk_leavesGr]) >>
      simp [ADD_COMM]) >>
  gen_tac >>
  `CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) =
   CL_Semantics_interp L rho (CL_Semantics_mkPisAV
       (D.pars mm (CL_Level_substFn phi cv.levelParams us) ++ D.ids mm (CL_Level_substFn phi cv.levelParams us))
       (CL_Term_Term_sort (D.w (CL_Level_substFn phi cv.levelParams us))))` by
    (qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_FormerRead_def]) >>
     strip_tac >> first_x_assum (qspec_then `CL_Level_substFn phi cv.levelParams us` mp_tac) >>
     simp [] >> metis_tac [CL_Model_mkPisAV_sort_inj]) >>
  simp [] >> metis_tac [CL_Model_EnvModelM_member_mem_tower]
QED

(* Lean: ConLeche.Model.grp_typeT_wd  Model_Inductives_ContWalk.lean:328 *)
Theorem CL_Model_grp_typeT_wd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             ALL_DISTINCT lps ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpTy L env mp D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(p:CL_Name # CL_Expr).
                               MEM p grp ==>
                               (!(ta:CL_Term_Term).
                                  CL_Verify_denote (FST mp) env phi hi (SND p) = SOME ta ==>
                                  (!(rho:num -> 'V).
                                     CL_Semantics_Sat L Deltah rho ==> CL_Semantics_WellDenoted L rho ta)))))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  mp_tac (Q.SPECL [`env`,`phi`,`mp`] (MP (Q.SPEC `L` CL_Model_grp_typeT) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  (impl_tac >- simp []) >> disch_then (qspec_then `D` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `lps` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `us` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`hi`,`ds`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `dsa` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `grp` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `p` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> gvs [] >>
  `CL_Semantics_SpineFit L (\j. rho (j + LENGTH Deltah)) (TAKE (LENGTH ds) ab)
      (MAP (CL_Semantics_interp L rho) dsa) /\
   (!a. MEM a dsa ==> CL_Semantics_WellDenoted L rho a)` by metis_tac [] >>
  `LENGTH dsa = LENGTH ds` by metis_tac [CL_Verify_DenoteSpine_length] >>
  qabbrev_tac `tau = CL_Model_substTau (LENGTH ds) (LENGTH Deltah) (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm)` >>
  `!j. CL_Semantics_WellDenoted L (CL_Semantics_shiftE 0 0 rho) (tau j)` by
    (rw [Abbr `tau`, CL_Model_substTau_def, CL_Semantics_shiftE_zero_zero, CL_Semantics_WellDenoted_bvar] >>
     first_x_assum irule >> irule contwalk_getD_mem >> decide_tac) >>
  `CL_Model_keyFrame L dsa (LENGTH Deltah) rho = CL_Semantics_substE L tau 0 rho` by
    (unabbrev_all_tac >> irule CL_Model_keyFrame_eq_substE >> simp []) >>
  `CL_Semantics_WellDenoted L (CL_Model_keyFrame L dsa (LENGTH Deltah) rho)
      (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u))` by
    (mp_tac (Q.SPECL [`CL_Term_Term_sort u`, `TAKE (LENGTH (ds:CL_Expr list)) ab`,
       `DROP (LENGTH (ds:CL_Expr list)) ab`, `\j. rho (j + LENGTH (Deltah:CL_Term_Term list))`,
       `MAP (CL_Semantics_interp L rho) dsa`]
       (MP (Q.SPEC `L` CL_Model_wellDenoted_mkPisAV_append)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
     fs [CL_Model_keyFrame_def, TAKE_DROP, CL_Model_WellDenotedTy_def]) >>
  mp_tac (MP (Q.SPEC `L` CL_Semantics_WellDenoted_substAV) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  disch_then (qspecl_then [`tau`, `CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u)`, `0`, `rho`] mp_tac) >>
  simp [CL_Term_Term_substAV_mkPisAV, CL_Term_Term_substAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.grpS_readT  Model_Inductives_ContWalk.lean:367 *)
Theorem CL_Model_grpS_readT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          LENGTH D.names = D.k ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             ALL_DISTINCT lps ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpTy L env mp D hi us ds grp ==>
                         (!(q:num).
                            q < LENGTH ds + D.k ==>
                            CL_Expr_WScoped (hi + LENGTH grp) (CL_Model_grpS D hi grp ds q) /\
                            CL_Expr_looseBVarsBounded 0 (CL_Model_grpS D hi grp ds q) /\
                            CL_Verify_denote (FST mp) env phi (hi + LENGTH grp)
                              (CL_Model_grpS D hi grp ds q) =
                              SOME (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp) q)))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_Expr_WScoped (hi + LENGTH grp) (CL_Model_grpS D hi grp ds q) /\
   CL_Expr_looseBVarsBounded 0 (CL_Model_grpS D hi grp ds q) /\
   (?v. CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) (CL_Model_grpS D hi grp ds q) = SOME v)` suffices_by
    (rw [] >> simp [CL_Model_grpX_def, CL_Option_getD_def]) >>
  Cases_on `q < LENGTH ds`
  >- (simp [CL_Model_grpS_def] >>
      `MEM (CL_List_getD ds q CL_instInhabitedExpr) ds` by metis_tac [contwalk_getD_mem] >>
      `CL_Expr_WScoped hi (CL_List_getD ds q CL_instInhabitedExpr) /\
       CL_Expr_looseBVarsBounded 0 (CL_List_getD ds q CL_instInhabitedExpr)` by metis_tac [] >>
      conj_tac >- (irule CL_Expr_WScoped_mono >> qexists_tac `hi` >> simp []) >> simp [] >>
      metis_tac [contwalk_denote_getD_lift]) >>
  `?i. i < LENGTH grp /\ FST (EL i grp) = CL_Model_LfpDatum_member D (q - LENGTH ds) /\
       CL_Model_grpS D hi grp ds q = CL_Expr_fvar (hi + i) (SND (EL i grp))` by
    (irule contwalk_grpS_member >> fs [CL_Model_GrpTy_def, ETA_THM] >> decide_tac) >>
  `CL_Expr_WScoped hi (SND (EL i grp))` by
    (mp_tac (Q.SPECL [`env`,`phi`,`mp`] (MP (Q.SPEC `L` CL_Model_grp_typeT) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
     (impl_tac >- simp []) >> disch_then (qspec_then `D` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `lps` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `us` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`hi`,`ds`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `dsa` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `grp` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `EL i grp` mp_tac) >>
     (impl_tac >- simp [EL_MEM]) >> simp []) >>
  simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def, CL_Verify_denote_fvar] >>
  irule CL_Expr_WScoped_mono >> qexists_tac `hi` >> simp []
QED

(* Lean: ConLeche.Model.substE_grpT  Model_Inductives_ContWalk.lean:398 *)
Theorem CL_Model_substE_grpT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             ALL_DISTINCT lps ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpTy L env mp D hi us ds grp ==>
                         (!(Y:num -> 'V) (rho:num -> 'V).
                            CL_Semantics_substE L
                              (CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
                                 (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp)))
                              0
                              (CL_Semantics_consList
                                 (CL_Model_grpVals L D (CL_Level_substFn phi lps us) grp
                                    (CL_Model_keyFrame L dsa hi rho)
                                    Y)
                                 rho) =
                              CL_Model_LfpDatum_frame L D (CL_Level_substFn phi lps us)
                                (CL_Model_keyFrame L dsa hi rho)
                                Y))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qabbrev_tac `psi = CL_Level_substFn phi lps us` >>
  qabbrev_tac `rhop = CL_Model_keyFrame L dsa hi rho` >>
  qabbrev_tac `vs = CL_Model_grpVals L D psi grp rhop Y` >>
  `LENGTH vs = LENGTH grp` by simp [Abbr `vs`, CL_Model_grpVals_def] >>
  `LENGTH dsa = LENGTH ds` by metis_tac [CL_Verify_DenoteSpine_length] >>
  simp [CL_Model_substE_substTau, CL_Model_LfpDatum_frame_def] >>
  MK_COMB_TAC
  >- (AP_TERM_TAC >>
      irule MAP_CONG >> simp [] >> rpt strip_tac >>
      rename1 `MEM mm (COUNT_LIST D.k)` >>
      `mm < D.k` by fs [MEM_COUNT_LIST] >>
      `mm + LENGTH ds - LENGTH ds = mm` by decide_tac >>
      `?i. i < LENGTH grp /\ FST (EL i grp) = CL_Model_LfpDatum_member D (mm + LENGTH ds - LENGTH ds) /\
           CL_Model_grpS D hi grp ds (mm + LENGTH ds) = CL_Expr_fvar (hi + i) (SND (EL i grp))` by
        (irule contwalk_grpS_member >> rpt conj_tac >>
         TRY (first_assum ACCEPT_TAC) >>
         TRY (fs [CL_Model_GrpTy_def, ETA_THM]) >> decide_tac) >>
      `FST (EL i grp) = CL_Model_LfpDatum_member D mm` by metis_tac [] >>
      `(hi + LENGTH grp) - 1 - (hi + i) = LENGTH grp - 1 - i` by decide_tac >>
      simp [CL_Model_grpX_def, CL_Option_getD_def, CL_Verify_denote_fvar, CL_Semantics_interp_bvar] >>
      `CL_Semantics_consList vs rho (LENGTH grp - 1 - i) = EL i vs` by
        (irule (MP (Q.SPEC `L` CL_Model_consList_getElem_pos)
          (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >> simp []) >>
      `LENGTH grp - 1 - i = LENGTH grp - (i + 1)` by decide_tac >>
      `CL_Semantics_consList vs rho (LENGTH grp - (i + 1)) = EL i vs` by metis_tac [] >>
      simp [] >> simp [Abbr `vs`, CL_Model_grpVals_def, EL_MAP, CL_Model_idxOf_member]) >>
  rw [FUN_EQ_THM, Abbr `rhop`, CL_Model_keyFrame_def] >>
  rename1 `CL_Semantics_consList (MAP (CL_Semantics_interp L rho) dsa) _ q` >>
  PURE_ONCE_REWRITE_TAC [Q.SPEC `MAP (CL_Semantics_interp L rho) dsa`
    (MP (Q.SPEC `L` CL_Model_consList_map_apply) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))] >>
  Cases_on `q < LENGTH ds` >> simp []
  >- (`LENGTH ds - (q + 1) < LENGTH ds` by decide_tac >>
      `CL_Verify_denote (FST mp) env phi (hi + LENGTH grp)
         (CL_List_getD ds (LENGTH ds - (q + 1)) CL_instInhabitedExpr) =
       SOME (CL_Term_Term_liftN (LENGTH grp)
         (CL_List_getD dsa (LENGTH ds - (q + 1)) CL_Term_instInhabitedTerm) 0)` by
        metis_tac [contwalk_denote_getD_lift] >>
      simp [CL_Model_grpX_def, CL_Model_grpS_def, CL_Option_getD_def] >>
      PURE_ONCE_REWRITE_TAC
        [GSYM (ASSUME ``LENGTH (vs:'V list) = LENGTH (grp:(CL_Name # CL_Expr) list)``)] >>
      simp [CL_Model_interp_liftN_consList] >>
      simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP]) >>
  `hi + (q + LENGTH grp) - LENGTH ds = (hi + q - LENGTH ds) + LENGTH vs` by decide_tac >>
  qpat_x_assum `hi + (q + LENGTH grp) - LENGTH ds = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  MATCH_ACCEPT_TAC CL_Semantics_consList_apply_add
QED
