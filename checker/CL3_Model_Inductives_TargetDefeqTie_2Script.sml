Theory CL3_Model_Inductives_TargetDefeqTie_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel
  CLT_Model_Rules_Inputs CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Term_Subst
  CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CL_Verify_Subst_1 CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Verify_Leaves_1 CLT_Rules_Rel
  CL_Model_CtxOkKit_1 CL_Kernel_ExprOps_1 CL_Model_Rules_Sound_1 CLT_Model_Rules_Motive
  CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Sat CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_BlockRecRule_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_TargetCallKit_1 CL3_Model_Inductives_TargetCallKit_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_ClassMatchRun_1 CL3_Verify_Inductives_ClassMatchRun_2
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Verify_Inductives_RecCheckScope_1
  CL3_Verify_Inductives_RecCheckScope_2 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_TargetDefeqTie_1 CLT_Verify_InferLeaves
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.param_read_eq  Model_Inductives_TargetDefeqTie.lean:304 *)
Theorem CL_Model_param_read_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num).
          (!(n:CL_Name) (psi:CL_Name -> num) (m:num) (k:num). CL_Term_Term_liftN m (mT n psi) k = mT n psi) ==>
          CL_Model_Rules_RulesInputs L envT mT phi ==>
          (!(FF:num) (D:num) (pfvs:CL_Expr list).
             CL_Model_FvarList D (REVERSE pfvs) ==>
             (!(sigma:num -> 'V) (Delta:CL_Term_Term list).
                CL_Model_WalkCtx L envT mT phi D sigma Delta (REVERSE pfvs) ==>
                (!(names:CL_Name list) (lvls:CL_Level list) (formerTys:CL_Expr list) (hv:'V list).
                   LENGTH hv = LENGTH formerTys ==>
                   (!(t:num).
                      t < LENGTH formerTys ==>
                      ~CL_Expr_hasFvar (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      CL_Expr_looseBVarsBounded 0 (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      CL_Verify_ConstsBound envT (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      (?(TT:CL_Term_Term).
                         CL_Verify_denote mT envT phi 0 (CL_List_getD formerTys t CL_instInhabitedExpr) =
                           SOME TT /\
                         (!(sigma1:num -> 'V). CL_Model_WellDenotedTy L sigma1 TT) /\
                         (!(sigma1:num -> 'V).
                            L.Mem (CL_List_getD hv t (CL_SetTheory_pt L)) (CL_Semantics_interp L sigma1 TT)))) ==>
                   (!(n:CL_Name) (t:num).
                      CL_List_findIdxQ (\(x:CL_Name). x = n) names = SOME t ==>
                      t < LENGTH formerTys /\
                      (?(ci:CL_ConstantInfo).
                         CL_Env_findQ envT n = SOME ci /\
                         LENGTH lvls = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
                         (!(sigma1:num -> 'V).
                            CL_Semantics_interp L sigma1
                              (mT n
                                 (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams lvls)) =
                              CL_List_getD hv t (CL_SetTheory_pt L)))) ==>
                   (!(a:CL_Expr) (b:CL_Expr).
                      CL_ParamMatch (CL_fueledOps CL_CheckMode_verified FF) envT (D + LENGTH formerTys)
                        (CL_targetAbs names lvls (CL_targetHoles formerTys D))
                        pfvs
                        a
                        b ==>
                      (!(x:'V) (y:'V).
                         OPTION_MAP (CL_Semantics_interp L sigma) (CL_Verify_denote mT envT phi D a) =
                           SOME x ==>
                         OPTION_MAP (CL_Semantics_interp L sigma) (CL_Verify_denote mT envT phi D b) =
                           SOME y ==>
                         x <> CL_SetTheory_pt L ==>
                         y <> CL_SetTheory_pt L ==>
                         x = y)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘!n psi k. CL_Term_Term_liftN 1 (mT n psi) k = mT n psi’ by
    (rpt gen_tac >> simp []) >>
  ‘!i z. oEL i pfvs = SOME z ==> ?ty. z = CL_Expr_fvar i ty’ by
    (qpat_assum ‘CL_Model_FvarList D (REVERSE pfvs)’
      (ACCEPT_TAC o MATCH_MP CL_Model_fvarList_rev_getElem)) >>
  ‘!z. MEM z pfvs ==> CL_Expr_WScoped D z’ by
    fs [CL_Model_FvarList_def, MEM_REVERSE] >>
  qabbrev_tac ‘rho = CL_Semantics_consList hv sigma’ >>
  qabbrev_tac ‘absM = CL_targetAbs names lvls (CL_targetHoles formerTys D)’ >>
  ‘!e. CL_Expr_fvarsBelow (LENGTH pfvs) e ==>
      OPTION_MAP (CL_Semantics_interp L rho)
        (CL_Verify_denote mT envT phi (D + LENGTH formerTys)
          (absM (CL_targetCanonParams pfvs e))) =
      OPTION_MAP (CL_Semantics_interp L sigma) (CL_Verify_denote mT envT phi D e)’ by
    (rpt strip_tac >>
     ‘CL_Expr_ErasedEq (CL_targetCanonParams pfvs e) e’ by
       (irule CL_Model_canon_erasedEq >> simp []) >>
     ‘CL_Verify_denote mT envT phi D (CL_targetCanonParams pfvs e) =
      CL_Verify_denote mT envT phi D e’ by
       (irule CL_Verify_denote_erasedEq >> simp []) >>
     pop_assum (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     ‘CL_Model_ReadAgree
        (CL_Model_AbsAgree L (LENGTH formerTys) 0
          (\t. CL_List_getD hv t (CL_SetTheory_pt L)))
        (CL_Verify_denote mT envT phi (D + LENGTH formerTys)
          (absM (CL_targetCanonParams pfvs e)))
        (CL_Verify_denote mT envT phi (D + LENGTH formerTys)
          (CL_targetCanonParams pfvs e))’ by
       (qunabbrev_tac ‘absM’ >>
        qpat_x_assum ‘CL_SetTheory L’ (fn hL =>
          qpat_x_assum ‘CL_Model_EnvModel L envT mT’ (fn hm =>
            qspecl_then [‘phi’, ‘names’, ‘lvls’, ‘formerTys’, ‘D’,
                          ‘\t. CL_List_getD hv t (CL_SetTheory_pt L)’]
              mp_tac (MP (Q.SPECL [‘envT’, ‘mT’]
                (MP (Q.SPEC ‘L’ CL_Model_targetAbs_read) hL)) hm))) >>
        impl_tac >- (simp [] >> metis_tac []) >>
        disch_then (qspecl_then [‘CL_targetCanonParams pfvs e’, ‘0’, ‘[]’, ‘[]’] mp_tac) >>
        simp [CL_Model_LocList_nil, CL_Expr_instantiateList_nil]) >>
     qunabbrev_tac ‘rho’ >>
     irule CL_Model_readAgree_lift >> simp [] >>
     conj_tac >- (irule CL_targetCanonParams_WScoped >> simp []) >>
     qexists_tac ‘\t. CL_List_getD hv t (CL_SetTheory_pt L)’ >>
     simp []) >>
  qpat_x_assum ‘CL_ParamMatch _ _ _ _ _ _ _’ mp_tac >>
  simp [CL_ParamMatch_def, CL_fueledOps_def, CL_Expr_fvarB_eq, GSYM CL_Expr_fvarsBelow_iff] >>
  strip_tac >>
  qabbrev_tac ‘aaE = absM (CL_targetCanonParams pfvs a)’ >>
  qabbrev_tac ‘baE = absM (CL_targetCanonParams pfvs b)’ >>
  ‘OPTION_MAP (CL_Semantics_interp L rho)
      (CL_Verify_denote mT envT phi (D + LENGTH formerTys) aaE) = SOME x’ by
    (qunabbrev_tac ‘aaE’ >> first_x_assum (qspec_then ‘a’ mp_tac) >> simp []) >>
  ‘OPTION_MAP (CL_Semantics_interp L rho)
      (CL_Verify_denote mT envT phi (D + LENGTH formerTys) baE) = SOME y’ by
    (qunabbrev_tac ‘baE’ >> first_x_assum (qspec_then ‘b’ mp_tac) >> simp [] )
  >- (qpat_x_assum ‘(aaE:CL_Expr) = baE’ SUBST_ALL_TAC >> metis_tac [SOME_11]) >>
  qabbrev_tac ‘d = D + LENGTH formerTys’ >>
  qabbrev_tac ‘xs = REVERSE (CL_targetHoles formerTys D) ++ REVERSE pfvs’ >>
  ‘?Del. CL_Model_FvarList d xs /\ CL_Model_WalkCtx L envT mT phi d rho Del xs’ by
    (qunabbrev_tac ‘d’ >> qunabbrev_tac ‘xs’ >> qunabbrev_tac ‘rho’ >>
     irule CL_Model_walkCtx_holes >> simp [] >> metis_tac []) >>
  ‘!e. CL_Expr_fvarsBelow (LENGTH pfvs) e ==>
      !l. MEM l (CL_Expr_fvarLeaves (absM (CL_targetCanonParams pfvs e))) ==>
        MEM (CL_Expr_fvar (FST l) (SND l)) xs’ by
    (rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
     qunabbrev_tac ‘absM’ >> qunabbrev_tac ‘xs’ >>
     drule CL_targetAbs_fvarLeaves >> strip_tac
     >- (drule_all CL_Model_canon_leaves >>
         disch_then (qx_choose_then ‘z’ strip_assume_tac) >>
         ‘?i. oEL i pfvs = SOME z’ by metis_tac [MEM_EL, oEL_EQ_EL] >>
         ‘?ty. z = CL_Expr_fvar i ty’ by metis_tac [] >>
         qpat_x_assum ‘z = CL_Expr_fvar i ty’ SUBST_ALL_TAC >>
         qpat_x_assum ‘MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar i ty))’
           (strip_assume_tac o REWRITE_RULE [CL_Expr_fvarLeaves_def, MEM]) >>
         simp [MEM_APPEND, MEM_REVERSE] >> disj2_tac >>
         qpat_assum ‘CL_Model_WalkCtx L envT mT phi D sigma Delta (REVERSE pfvs)’
           (mp_tac o PURE_REWRITE_RULE [MEM_REVERSE, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def] o
             Q.SPEC ‘CL_Expr_fvar i ty’ o List.last o CONJUNCTS o
             REWRITE_RULE [CL_Model_WalkCtx_def]) >>
         disch_then (fn th =>
           qpat_assum ‘MEM (CL_Expr_fvar i ty) pfvs’ (mp_tac o Q.SPEC ‘l’ o MP th)) >>
         simp [])
     >- (qpat_assum ‘MEM h (CL_targetHoles _ _)’
           (mp_tac o SIMP_RULE (srw_ss()) [CL_targetHoles_def, MEM_MAP, MEM_COUNT_LIST]) >>
         disch_then (qx_choose_then ‘j’ strip_assume_tac) >>
         ‘~CL_Expr_hasFvar (CL_List_getD formerTys j CL_instInhabitedExpr)’ by
           (qpat_assum ‘!t. t < LENGTH formerTys ==> _’ (qspec_then ‘j’ mp_tac) >> simp []) >>
         gvs [CL_Expr_fvarLeaves_def, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar,
              MEM_APPEND, MEM_REVERSE])) >>
  ‘!E t. CL_inferTypeCore CL_CheckMode_verified F envT FF d E = CL_Except_ok t ==>
      (!l. MEM l (CL_Expr_fvarLeaves E) ==> MEM (CL_Expr_fvar (FST l) (SND l)) xs) ==>
      ?r. CL_Verify_denote mT envT phi d E = SOME r /\
          CL_Model_Rules_Frame d E /\ CL_Model_CtxOk L envT mT phi d Del E /\
          CL_Model_Rules_Graded L Del r’ by
    (rpt gen_tac >> disch_tac >> disch_tac >>
     drule CL_Rules_inferTypeCore_bridge >> strip_tac >>
     drule CL_infer_full_bvarClosed >> strip_tac >>
     ‘CL_Expr_WScoped d E’ by (irule CL_Model_wscoped_of_leaves_mem >> metis_tac []) >>
     ‘CL_Expr_LeavesBounded E’ by
       (simp [CL_Expr_LeavesBounded_def] >> rpt strip_tac >>
        fs [CL_Model_WalkCtx_def] >>
        metis_tac [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]) >>
     ‘?r. CL_Verify_denote mT envT phi d E = SOME r’ by
       (irule CL_Model_acceptedReads_of >> metis_tac []) >>
     qexists_tac ‘r’ >> simp [] >>
     irule CL_Model_WalkCtx_subjOkL >>
     simp [CL_Model_IhTyped_def] >> metis_tac []) >>
  qpat_assum ‘!E t. CL_inferTypeCore _ _ _ _ _ E = CL_Except_ok t ==> _’
    (qspecl_then [‘aaE’, ‘ta’] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- (qunabbrev_tac ‘aaE’ >> metis_tac []) >>
  disch_then (qx_choose_then ‘ra’ strip_assume_tac) >>
  qpat_assum ‘!E t. CL_inferTypeCore _ _ _ _ _ E = CL_Except_ok t ==> _’
    (qspecl_then [‘baE’, ‘tb’] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- (qunabbrev_tac ‘baE’ >> metis_tac []) >>
  disch_then (qx_choose_then ‘rb’ strip_assume_tac) >>
  ‘CL_Rules_DefEq envT d aaE baE’ by (irule CL_Rules_isDefEqCore_bridge >> metis_tac []) >>
  ‘CL_Model_Rules_DefEqSem L envT mT phi d aaE baE’ by
    (irule CL_Model_Rules_defeq_sound >> simp []) >>
  ‘CL_Semantics_Sat L Del rho’ by fs [CL_Model_WalkCtx_def] >>
  ‘CL_Semantics_interp L rho ra = x’ by fs [] >>
  ‘CL_Semantics_interp L rho rb = y’ by fs [] >>
  ‘CL_Model_CtxOkS L envT mT phi d Del aaE’ by
    (irule CL_Model_CtxOk_toS >> simp []) >>
  ‘CL_Model_CtxOkS L envT mT phi d Del baE’ by
    (irule CL_Model_CtxOk_toS >> simp []) >>
  ‘CL_Model_LeavesGr L envT mT phi d aaE rho’ by
    (irule CL_Model_CtxOk_leavesGr >> metis_tac []) >>
  ‘CL_Model_LeavesGr L envT mT phi d baE rho’ by
    (irule CL_Model_CtxOk_leavesGr >> metis_tac []) >>
  ‘CL_Semantics_WellDenoted L rho ra’ by fs [CL_Model_Rules_Graded_def] >>
  ‘CL_Semantics_WellDenoted L rho rb’ by fs [CL_Model_Rules_Graded_def] >>
  qpat_assum ‘CL_Model_Rules_DefEqSem _ _ _ _ _ _ _’
    (mp_tac o DISCH_ALL o Q.SPEC ‘rho’ o UNDISCH o UNDISCH o UNDISCH o UNDISCH o
      Q.SPECL [‘Del’, ‘ra’, ‘rb’] o UNDISCH o UNDISCH o
      REWRITE_RULE [CL_Model_Rules_DefEqSem_def]) >>
  simp []
QED
