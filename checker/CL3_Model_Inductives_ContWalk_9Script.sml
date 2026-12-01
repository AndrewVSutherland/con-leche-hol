Theory CL3_Model_Inductives_ContWalk_9
Ancestors
  list indexedLists rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Rules_Rel
  CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL_Semantics_Interp_1 CL_Verify_Shift_1
  CL_Semantics_WellDenoted_1 CLT_Model_Rules_Inputs CL_Semantics_Sat_1 CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CL_Verify_Denote_Inst_1 CLT_Term_Subst CL_Semantics_Kit_1 CL_Model_Env_EnvModel_1
  CLT_Model_Currency CLT_Model_Rules_Motive CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CLT_SetTheory_Derive_LfpTuple CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_FamilyRun_1
  CL3_Model_Inductives_FamilyRun_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Reading_SubstFvars_1 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Model_Inductives_ContSubst_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.crest_readT  Model_Inductives_ContWalk.lean:453 *)
Theorem CL_Model_crest_readT:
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
                         (!(c:num) (j:num).
                            c < D.k ==>
                            j < D.nctors c ==>
                            (!(cv:CL_ConstantVal) (nF:num) (iT:CL_Name).
                               CL_Env_findQ env (D.ctorName c j) =
                                 SOME (CL_ConstantInfo_ctorInfo cv (LENGTH ds) nF iT) ==>
                               cv.levelParams = lps /\
                               (?(crest:CL_Expr) (ab:CL_Term_Term list).
                                  CL_nestCrest (MAP (\(x:CL_Name # CL_Expr). FST x) grp) us ds
                                    (CL_grpHoles hi grp)
                                    (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                                    SOME crest /\
                                  CL_Semantics_FieldsEqOn L
                                    (REVERSE
                                       (D.params (CL_Level_substFn phi lps us) ++
                                          CL_Model_LfpDatum_holeTys D (CL_Level_substFn phi lps us)))
                                    ab
                                    (D.fields (CL_Level_substFn phi lps us) c j) /\
                                  LENGTH ab = nF /\
                                  CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) crest =
                                    SOME
                                      (CL_Semantics_mkPisAV
                                         (CL_Term_Term_substTele
                                            (CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
                                               (CL_Model_grpX L env (FST mp) phi D hi grp ds
                                                  (hi + LENGTH grp)))
                                            0
                                            ab)
                                         (CL_Term_Term_substAV
                                            (CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
                                               (CL_Model_grpX L env (FST mp) phi D hi grp ds
                                                  (hi + LENGTH grp)))
                                            (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
                                               (D.resIdx (CL_Level_substFn phi lps us) c j))
                                            (LENGTH ab)))))))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  ‘CL_Model_LfpCtorReads L (FST mp) env D’ by
    fs [CL_Model_EnvModelM_def] >>
  fs [CL_Model_LfpCtorReads_def] >>
  qpat_x_assum ‘!c. c < D.k ==> _’ (qspecl_then [‘c’] mp_tac) >>
  simp [] >> disch_then (qspec_then ‘j’ mp_tac) >> simp [] >>
  strip_tac >> fs [] >>
  ‘cv.levelParams = lps’ by
    (qpat_x_assum ‘!mm. mm < D.k ==> ?(cv:CL_ConstantVal) caps. _ /\ cv.levelParams = lps’
       (qspec_then ‘c’ mp_tac) >>
     qpat_x_assum ‘!mm. mm < D.k ==> ?(cv':CL_ConstantVal) caps. _ /\ cv'.levelParams = cv.levelParams’
       (qspec_then ‘c’ mp_tac) >> simp [] >> metis_tac [SOME_11, CL_ConstantInfo_11]) >>
  simp [] >>
  qpat_x_assum ‘!psi. LENGTH (D.params psi) = _ /\ _’
    (qspec_then ‘CL_Level_substFn phi lps us’ strip_assume_tac) >>
  ‘!c. MEM c (MAP FST grp) <=> MEM c D.names’ by
    (qpat_x_assum ‘CL_Model_GrpTy _ _ _ _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_GrpTy_def, ETA_AX]) >> first_assum ACCEPT_TAC) >>
  ‘!i. i < LENGTH ds ==> CL_Model_grpS D hi grp ds i = CL_List_getD ds i CL_instInhabitedExpr’ by
    simp [CL_Model_grpS_def] >>
  ‘!mm. mm < D.k ==>
     CL_Model_grpS D hi grp ds (LENGTH ds + mm) =
     CL_List_getD (CL_grpHoles hi grp)
       (CL_List_idxOf (CL_List_getD D.names mm CL_Name_anonymous) (MAP FST grp)) CL_instInhabitedExpr’ by
    (rpt strip_tac >>
     ‘~(LENGTH ds + mm < LENGTH ds) /\ LENGTH ds + mm - LENGTH ds = mm’ by decide_tac >>
     simp [CL_Model_grpS_def, CL_Model_LfpDatum_member_def, ETA_AX]) >>
  ‘LENGTH (CL_grpHoles hi grp) = LENGTH grp’ by simp [CL_grpHoles_def] >>
  ‘!i. i < LENGTH ds + D.k ==>
     CL_Expr_WScoped (hi + LENGTH grp) (CL_Model_grpS D hi grp ds i) /\
     CL_Expr_looseBVarsBounded 0 (CL_Model_grpS D hi grp ds i) /\
     CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) (CL_Model_grpS D hi grp ds i) =
       SOME (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp) i)’ by
    (rpt (gen_tac ORELSE disch_tac) >>
     drule CL_Model_grpS_readT >> disch_then (qspecl_then [‘env’, ‘phi’, ‘mp’] mp_tac) >>
     simp [] >> disch_then (qspec_then ‘D’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘lps’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘us’ mp_tac) >> simp [] >>
     disch_then (qspecl_then [‘hi’, ‘ds’] mp_tac) >> simp [] >>
     disch_then (qspec_then ‘dsa’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘grp’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘i’ mp_tac) >> simp []) >>
  ‘CL_nestCanonCrest D.names (MAP CL_Level_param lps) (LENGTH ds) cv.type = SOME A’ by fs [] >>
  ‘?crest. CL_nestCrest (MAP FST grp) us ds (CL_grpHoles hi grp)
      (CL_Expr_instantiateLevelParams lps us cv.type) = SOME crest /\
    CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) crest = SOME
      (CL_Semantics_mkPisAV
        (CL_Term_Term_substTele
          (CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
            (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp))) 0 ab)
        (CL_Term_Term_substAV
          (CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
            (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp)))
          (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
            (D.resIdx (CL_Level_substFn phi lps us) c j)) (LENGTH ab)))’ by
    (drule CL_Model_frameCrest_read >>
     disch_then (qspecl_then [‘env’, ‘FST mp’, ‘phi’, ‘D.names’, ‘MAP FST grp’,
       ‘lps’, ‘LENGTH ds’, ‘us’, ‘ds’, ‘CL_grpHoles hi grp’, ‘hi + LENGTH grp’,
       ‘CL_Model_grpS D hi grp ds’, ‘CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp)’,
       ‘cv.type’, ‘A’, ‘ab’,
       ‘CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
         (D.resIdx (CL_Level_substFn phi lps us) c j)’] mp_tac) >> simp []) >>
  qexistsl_tac [‘crest’, ‘ab’] >> simp [ETA_AX]
QED

(* Lean: ConLeche.Model.crest_frameT  Model_Inductives_ContWalk.lean:509 *)
Theorem CL_Model_crest_frameT:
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
                            (!(e:CL_Expr) (crest:CL_Expr).
                               ~CL_Expr_hasFvar e ==>
                               CL_Expr_looseBVarsBounded 0 e ==>
                               CL_nestCrest (MAP (\(x:CL_Name # CL_Expr). FST x) grp) us ds
                                 (CL_grpHoles hi grp)
                                 e =
                                 SOME crest ==>
                               CL_Model_Rules_Frame (hi + LENGTH grp) crest /\
                               CL_Model_CtxOkP L env (FST mp) phi (hi + LENGTH grp)
                                 (REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah)
                                 crest)))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >> ‘!x. MEM x (CL_grpHoles hi grp) ==>
          ?i. i < LENGTH grp /\ x = CL_Expr_fvar (hi+i) (SND (EL i grp))’ by
       simp [CL_grpHoles_def, MEM_MAPi, pairTheory.UNCURRY]
  >> ‘!i. i < LENGTH grp ==>
        CL_Expr_WScoped hi (SND (EL i grp)) /\
        CL_Expr_looseBVarsBounded 0 (SND (EL i grp)) /\
        (!l. MEM l (CL_Expr_fvarLeaves (SND (EL i grp))) ==>
             ?x. MEM x ds /\ MEM l (CL_Expr_fvarLeaves x)) /\
        (?ab u. CL_Verify_denote (FST mp) env phi hi (SND (EL i grp)) =
           SOME (CL_Semantics_mkPisAV
             (CL_Term_Term_substTele
               (CL_Model_substTau (LENGTH ds) hi
                 (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm)) 0 (DROP (LENGTH ds) ab))
             (CL_Term_Term_sort u)))’ by
       (drule CL_Model_grp_typeT >>
        disch_then (qspecl_then [‘env’, ‘phi’, ‘mp’] mp_tac) >> simp [] >>
        disch_then (qspec_then ‘D’ mp_tac) >> simp [] >>
        disch_then (qspec_then ‘lps’ mp_tac) >> simp [] >>
        disch_then (qspec_then ‘us’ mp_tac) >> simp [] >>
        disch_then (qspecl_then [‘hi’, ‘ds’] mp_tac) >> simp [] >>
        disch_then (qspec_then ‘dsa’ mp_tac) >> simp [] >>
        disch_then (qspec_then ‘grp’ mp_tac) >> simp [] >>
        disch_tac >> rpt strip_tac >>
        first_x_assum (qspec_then ‘EL i grp’ mp_tac) >> simp [EL_MEM] >> metis_tac [])
  >> ‘LENGTH (CL_grpHoles hi grp) = LENGTH grp’ by simp [CL_grpHoles_def]
  >> ‘!l. MEM l (CL_Expr_fvarLeaves crest) ==>
        ?x. MEM x (ds ++ CL_grpHoles hi grp) /\ MEM l (CL_Expr_fvarLeaves x)’ by
       (qspecl_then [‘MAP (\(p:CL_Name # CL_Expr). FST p) grp’, ‘us’, ‘ds’,
                      ‘CL_grpHoles hi grp’, ‘e’, ‘crest’] mp_tac CL_fvarLeaves_nestCrest >> simp [])
  >> ‘!l. MEM l (CL_Expr_fvarLeaves crest) ==>
        (?x. MEM x ds /\ MEM l (CL_Expr_fvarLeaves x)) \/
        (?i. i < LENGTH grp /\ l = (hi+i, SND (EL i grp)))’ by
       (rpt strip_tac >>
        qpat_x_assum ‘!l. MEM l (CL_Expr_fvarLeaves crest) ==> ?x. _’
          (drule_then strip_assume_tac) >>
        Cases_on ‘MEM x ds’ >- metis_tac [] >>
        ‘MEM x (CL_grpHoles hi grp)’ by fs [MEM_APPEND] >>
        qpat_x_assum ‘!x. MEM x (CL_grpHoles hi grp) ==> _’
          (drule_then strip_assume_tac) >>
        fs [CL_Expr_fvarLeaves_def] >> metis_tac [])
  >> ‘!x. MEM x (ds ++ CL_grpHoles hi grp) ==> CL_ScB (hi + LENGTH grp) x’ by
       (PURE_REWRITE_TAC [MEM_APPEND] >> gen_tac >> disch_then strip_assume_tac
        >- (irule CL_ScB_mono >> qexists_tac ‘hi’ >> simp [CL_ScB_def, LESS_EQ_ADD] >> metis_tac []) >>
        qpat_x_assum ‘!x. MEM x (CL_grpHoles hi grp) ==> _’
          (drule_then strip_assume_tac) >>
        qpat_x_assum ‘x = CL_Expr_fvar _ _’ SUBST_ALL_TAC >>
        irule CL_ScB_fvar >> simp [] >>
        irule CL_ScB_mono >> qexists_tac ‘hi’ >> simp [CL_ScB_def, LESS_EQ_ADD] >> metis_tac [])
  >> ‘CL_ScB 0 e’ by simp [CL_ScB_def, CL_Expr_WScoped_of_not_hasFvar]
  >> ‘CL_ScB (hi + LENGTH grp) crest’ by
       (qspecl_then [‘MAP (\(p:CL_Name # CL_Expr). FST p) grp’, ‘us’, ‘ds’, ‘CL_grpHoles hi grp’,
                     ‘hi + LENGTH grp’, ‘e’, ‘crest’] mp_tac CL_ScB_of_nestCrest >> simp [])
  >> conj_tac
  >- (fs [CL_Model_Rules_Frame_def, CL_ScB_def, CL_Expr_LeavesBounded_def] >>
      rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >> gvs [] >> metis_tac [])
  >> irule CL_Model_CtxOkP_extend
  >> ‘LENGTH (CL_Model_grpTys L env (FST mp) phi hi grp) = LENGTH grp’ by
       simp [CL_Model_grpTys_def]
  >> simp [] >> rpt strip_tac >>
     qpat_x_assum ‘!l. MEM l (CL_Expr_fvarLeaves crest) ==> _ \/ _’ (drule_then strip_assume_tac)
  >- (disj1_tac >>
      qpat_x_assum ‘!x. MEM x ds ==> CL_Model_CtxOkP _ _ _ _ _ _ x’
        (qspec_then ‘x’ mp_tac) >>
      simp [CL_Model_CtxOkP_def] >> disch_then (qspec_then ‘l’ mp_tac) >> simp [])
  >> qpat_x_assum ‘l = (_,_)’ SUBST_ALL_TAC >> disj2_tac >> qexists_tac ‘i’ >> simp [] >>
     qpat_x_assum ‘!i. i < LENGTH grp ==> CL_Expr_WScoped _ _ /\ _’ (drule_then strip_assume_tac) >>
     conj_tac >- (irule CL_Expr_WScoped_mono >> metis_tac [LESS_EQ_ADD]) >>
     qabbrev_tac ‘ty = CL_Semantics_mkPisAV
             (CL_Term_Term_substTele
               (CL_Model_substTau (LENGTH ds) hi
                 (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm)) 0 (DROP (LENGTH ds) ab))
             (CL_Term_Term_sort u)’ >>
     ‘CL_Verify_denote (FST mp) env phi (hi+i) (SND (EL i grp)) =
        SOME (CL_Term_Term_liftN i ty 0)’ by
       (qspecl_then [‘env’, ‘phi’, ‘FST mp’] mp_tac CL_Verify_denote_lift >>
        impl_tac >- metis_tac [CL_Model_EnvModel_acval_closed] >>
        disch_then (qspecl_then [‘hi’, ‘SND (EL i grp)’] mp_tac) >> simp [] >>
        disch_then (qspec_then ‘hi+i’ mp_tac) >> simp []) >>
     qexists_tac ‘CL_Term_Term_liftN i ty 0’ >> simp [] >> conj_tac
  >- (‘LENGTH grp - (i + 1) < LENGTH grp’ by decide_tac >>
      simp [oEL_THM, EL_REVERSE] >>
      simp [CL_Model_grpTys_def, CL_Option_getD_def, GSYM ADD1])
  >> rpt strip_tac >> simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_liftN,
                            CL_Semantics_interp_liftN, CL_Semantics_shiftE_def]
  >> conj_tac >-
       (‘CL_Semantics_Sat L Deltah (\j. sigma (j+i))’ by
          (drule_all CL_Semantics_Sat_drop >> disch_then (qspec_then ‘i’ mp_tac) >>
           simp [rich_listTheory.DROP_DROP_T] >>
           ‘i + (LENGTH grp - i) = LENGTH grp’ by decide_tac >> simp [DROP_APPEND2]) >>
        drule CL_Model_grp_typeT_wd >>
        disch_then (qspecl_then [‘env’, ‘phi’, ‘mp’, ‘D’, ‘lps’, ‘us’, ‘hi’, ‘ds’, ‘dsa’,
           ‘grp’, ‘Deltah’, ‘EL i grp’, ‘ty’, ‘\j. sigma (j+i)’] mp_tac) >> simp [EL_MEM])
  >> simp [Abbr ‘ty’, CL_Semantics_IsTy_mkPisAV_sort]
QED

(* Lean: ConLeche.Model.frameVals_sat  Model_Inductives_ContWalk.lean:575 *)
Theorem CL_Model_frameVals_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
             (!(X:num -> 'V).
                CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
                CL_Semantics_Sat L (REVERSE (D.params psi ++ CL_Model_LfpDatum_holeTys D psi))
                  (CL_Model_LfpDatum_frame L D psi rhop X)))))
Proof
  rpt strip_tac >>
  ‘D.k <= D.N’ by metis_tac [CL_Model_EnvModelM_lfpClause_of_mem, CL_Model_LfpClause_def] >>
  simp [REVERSE_APPEND, CL_Model_LfpDatum_frame_def] >>
  irule CL_Model_sat_of_spineFit >> simp [] >>
  drule CL_Model_spineFit_of_lifted >>
  disch_then (qspecl_then [‘CL_Model_LfpDatum_holeTys D psi’,
    ‘MAP (CL_Model_LfpDatum_holeVal L D psi rhop X) (COUNT_LIST D.k)’, ‘[]’, ‘rhop’] mp_tac) >>
  simp [CL_Semantics_consList_def, CL_Model_LfpDatum_holeTys_def, LENGTH_COUNT_LIST] >>
  disch_then irule >> rpt strip_tac >>
  qexists_tac ‘CL_Semantics_mkPisAV (D.ids i psi) (CL_Term_Term_sort (D.w psi))’ >>
  simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST] >>
  metis_tac [CL_Model_LfpDatum_holeVal_mem, CL_SetTheory_InTupleSpace_toU]
QED
