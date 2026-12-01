Theory CL3_Model_Inductives_TargetCallFrame_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Name CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Env
  CLT_SetTheory_Derive_LfpTuple CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CL_Verify_InstLevels_1
  CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1 CL_Verify_EnvWF_1
  CLT_Model_Env_EnvModel CLT3_Kernel_ExprOps CLT_Model_Rules_Motive CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CL_Kernel_Name_1 CLT_Verify_Level CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_TargetNodeAdm_1
  CL3_Model_Inductives_TargetNodeAdm_2 CL3_Model_Inductives_TargetNodeAdm_3
  CL3_Model_Inductives_TargetNodeAdm_4 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
  CL3_Model_Inductives_TargetNodeDynOf_10 CL3_Model_Inductives_TargetNodeDynOf_13
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Capstone_1 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8
  CL3_Model_Reading_SubstFvars_1 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_PosDerivNodes_1
  CL3_Model_Inductives_PosDerivNodes_2 CL3_Model_Inductives_PosDerivNodes_3
  CL3_Model_Inductives_PosDerivNodes_4 CL3_Model_Inductives_PosDerivNodes_5 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetClass_2 CL3_Model_Inductives_TypeStep_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_TargetCallFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* proof-local abbreviations of terms (ML values; no new constants or theorems) *)
fun T s = let val l = DB.find s in #1 (#2 (hd (List.filter (fn ((_,n),_) => n = s) l))) end;
fun SPq th = SIMP_RULE bool_ss [PULL_FORALL, AND_IMP_INTRO] (T th);
fun ndtcl ttac th = (CONJUNCTS_THEN ttac th) handle HOL_ERR _ => CHOOSE_THEN ttac th;
val sat = REPEAT_TCL ndtcl ASSUME_TAC;
val mkT = ``mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list``;
val hiT = ``CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc (u:CL_PosTree)))``;
val psiT = ``CL_Level_substFn psi (cv:CL_ConstantVal).levelParams (CL_PosTree_key (u:CL_PosTree)).lvls``;
val dsaT = ``CL_Model_nodeDsaI (L:'V CL_SetTheory_ops) envI mk ctx psi (u:CL_PosTree)``;
val grpT = ``CL_PosTree_grp (u:CL_PosTree)``;
val dsT = ``(CL_PosTree_key (u:CL_PosTree)).ds``;
val usT = ``(CL_PosTree_key (u:CL_PosTree)).lvls``;
val DhT = ``CL_Model_stackCtx (L:'V CL_SetTheory_ops) envI (FST ^mkT) psi ctx (CL_PosTree_anc (u:CL_PosTree)) (REVERSE (CL_Model_BlockData_holeCtx (d:'V CL_Model_BlockData) psi))``;
val gT = ``CL_Model_grpTys (L:'V CL_SetTheory_ops) envI (FST ^mkT) psi ^hiT ^grpT``;
val kfT = ``CL_Model_keyFrame (L:'V CL_SetTheory_ops) ^dsaT ^hiT sigma``;
val gvT = ``CL_Model_grpVals (L:'V CL_SetTheory_ops) D ^psiT ^grpT ^kfT Y``;

(* Lean: ConLeche.Model.dyn_ctorFit  Model_Inductives_TargetCallFrame.lean:181 *)
Theorem CL_Model_dyn_ctorFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (ns:CL_PosTree list).
             CL_Model_DynCtx L FF envI envC mk mpC ctx d ns ==>
             (!(u:CL_PosTree).
                MEM u ns ==>
                (!(psi:CL_Name -> num) (m:num) (j:num).
                   m < (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname).k ==>
                   j <
                     (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname).nctors
                       m ==>
                   (?(cv:CL_ConstantVal) (nF:num) (iT:CL_Name) (ctors:(CL_ConstantVal # num) list) (crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts':CL_PosTree list).
                      CL_Env_findQ envI
                        ((CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname).ctorName
                           m
                           j) =
                        SOME (CL_ConstantInfo_ctorInfo cv (LENGTH (CL_PosTree_key u).ds) nF iT) /\
                      CL_groupCtors ctx (LENGTH (CL_PosTree_key u).ds)
                        (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp u)) =
                        SOME ctors /\
                      MEM (cv, nF) ctors /\
                      CL_nestCrest (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp u))
                        (CL_PosTree_key u).lvls
                        (CL_PosTree_key u).ds
                        (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u))) (CL_PosTree_grp u))
                        (CL_Expr_instantiateLevelParams cv.levelParams (CL_PosTree_key u).lvls cv.type) =
                        SOME crest /\
                      CL_PosD (CL_fueledOps CL_CheckMode_verified FF) envI ctx
                        (CL_PosJ_tele
                           (REVERSE
                              (CL_grpNews (CL_PosTree_key u).lvls (CL_PosTree_key u).ds
                                 (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                 (CL_PosTree_grp u)) ++
                              CL_PosTree_anc u)
                           (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)) + LENGTH (CL_PosTree_grp u))
                           nF
                           0
                           crest
                           ks
                           nds
                           cur)
                        ts' /\
                      (!(t:CL_PosTree). MEM t ts' ==> MEM t (CL_PosTree_kids u)) /\
                      LENGTH nds = nF /\
                      CL_Expr_looseBVarsBounded 0 crest /\
                      CL_Expr_looseBVarsBounded 0 cur /\
                      (!(i:num) (p:CL_Expr).
                         oEL i nds = SOME p ==>
                         CL_Expr_looseBVarsBounded 0 p /\
                         CL_Expr_WScoped
                           (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)) + LENGTH (CL_PosTree_grp u) + i)
                           p) /\
                      (!(sigma:num -> 'V).
                         CL_Semantics_Sat L
                           (CL_Model_stackCtx L envI (FST mk) psi ctx (CL_PosTree_anc u)
                              (REVERSE (CL_Model_BlockData_holeCtx d psi)))
                           sigma ==>
                         CL_Model_KeyFit L
                           (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname)
                           (CL_Model_nodepsi envC psi u)
                           (CL_Model_nodeDsaI L envI mk ctx psi u)
                           (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                           sigma ==>
                         (!(Y:num -> 'V).
                            CL_SetTheory_InTupleSpace L
                              ((CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname).w
                                 (CL_Model_nodepsi envC psi u))
                              (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname).N
                              (CL_Model_LfpDatum_idx L
                                 (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                    (CL_PosTree_key u).cname)
                                 (CL_Model_nodepsi envC psi u)
                                 (CL_Model_keyFrame L (CL_Model_nodeDsaI L envI mk ctx psi u)
                                    (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                    sigma))
                              Y ==>
                            (!(t:'V) (fs:'V list).
                               CL_Model_LfpDatum_HFits L
                                 (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                    (CL_PosTree_key u).cname)
                                 (CL_Model_nodepsi envC psi u)
                                 (CL_Model_keyFrame L (CL_Model_nodeDsaI L envI mk ctx psi u)
                                    (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                    sigma)
                                 Y
                                 t
                                 m
                                 j
                                 fs ==>
                               CL_Semantics_Sat L
                                 (REVERSE
                                    (CL_Model_grpTys L envI (FST mk) psi
                                       (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                       (CL_PosTree_grp u)) ++
                                    CL_Model_stackCtx L envI (FST mk) psi ctx (CL_PosTree_anc u)
                                      (REVERSE (CL_Model_BlockData_holeCtx d psi)))
                                 (CL_Semantics_consList
                                    (CL_Model_grpVals L
                                       (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                          (CL_PosTree_key u).cname)
                                       (CL_Model_nodepsi envC psi u)
                                       (CL_PosTree_grp u)
                                       (CL_Model_keyFrame L (CL_Model_nodeDsaI L envI mk ctx psi u)
                                          (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                          sigma)
                                       Y)
                                    sigma) /\
                               LENGTH fs = nF /\
                               (!(i:num) (nd:CL_Expr).
                                  oEL i nds = SOME nd ==>
                                  (?(nda:CL_Term_Term).
                                     CL_Verify_denote (FST mk) envI psi
                                       (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)) +
                                          LENGTH (CL_PosTree_grp u) +
                                          i)
                                       nd =
                                       SOME nda /\
                                     L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
                                       (CL_Semantics_interp L
                                          (CL_Semantics_consList (TAKE i fs)
                                             (CL_Semantics_consList
                                                (CL_Model_grpVals L
                                                   (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                                      (CL_PosTree_key u).cname)
                                                   (CL_Model_nodepsi envC psi u)
                                                   (CL_PosTree_grp u)
                                                   (CL_Model_keyFrame L
                                                      (CL_Model_nodeDsaI L envI mk ctx psi u)
                                                      (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc u)))
                                                      sigma)
                                                   Y)
                                                sigma))
                                          nda))))))))))))
Proof
  (* 0 *) rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  (* 1 *) `CL_PosNodeOk (CL_fueledOps CL_CheckMode_verified FF) envI ctx u /\ CL_Model_NodeSemAt L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx d psi)) u /\ CL_Model_ContCover L envI (SND mk) ctx /\ LENGTH (REVERSE (CL_Model_BlockData_holeCtx d psi)) = CL_NestCtx_hiAt ctx 0` by fs[T "CL_Model_DynCtx_def"] >>
  (* 2 *) drule_all (T "CL_Model_dyn_nodeBlock") >> disch_then sat >>
  (* 3 *) drule_all (T "CL_Model_dyn_dsaI") >> strip_tac >>
  (* 4 *) drule (T "CL_Model_posNodeOk_dsAnc") >> strip_tac >>
  (* 5 *) `CL_Model_nodepsi envC psi u = CL_Level_substFn psi cv.levelParams (CL_PosTree_key u).lvls` by simp[T "CL_Model_nodepsi_def"] >> pop_assum SUBST1_TAC >>
  (* 7 *) qpat_x_assum `CL_Model_NodeSemAt _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [T "CL_Model_NodeSemAt_def"]) >>
  (* 7b *) qabbrev_tac `D = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key u).cname` >>
  (* 8 *) qspecl_then [`L`,`envI`,`FST mk`,`psi`,`ctx`,`REVERSE (CL_Model_BlockData_holeCtx d psi)`,`CL_PosTree_anc u`] mp_tac (SPq "CL_Model_stackCtx_length_hi") >> impl_tac >- simp[] >> strip_tac >>
  (* 8b *) `!n. ctx.findQ n = CL_Env_findQ envI n` by fs[T "CL_Model_ContCover_def"] >>
  (* 9 *) `CL_Model_ContBlockOk envI ctx D` by fs[T "CL_Model_ContCover_def"] >>
  (* 10 *) qpat_assum `CL_PosNodeOk _ _ _ _` (assume_tac o CONJUNCT1 o REWRITE_RULE [T "CL_PosNodeOk_def"]) >>
  (* 11 *) pop_assum (assume_tac o SIMP_RULE bool_ss [TypeBase.case_def_of ``:CL_PosJ``] o MATCH_MP (T "CL_Model_posD_ctors_typed")) >> pop_assum (qx_choose_then `ctors` strip_assume_tac) >>
  (* 12 *) qpat_x_assum `CL_Model_ContBlockOk _ _ _` (strip_assume_tac o REWRITE_RULE [T "CL_Model_ContBlockOk_def"]) >> qpat_x_assum `!c. c < _ ==> ?nP' L. _` (qspec_then `m` mp_tac) >> impl_tac >- simp[] >> disch_then (qx_choosel_then [`nP1`,`Lc`] strip_assume_tac) >>
  (* 13 *) `CL_Model_InGrp D (CL_PosTree_grp u) m` by simp[] >> pop_assum (strip_assume_tac o REWRITE_RULE [T "CL_Model_InGrp_def"]) >>
  (* 14 *) drule (T "CL_groupCtors_spec") >> disch_then (qspec_then `CL_Model_LfpDatum_member D m` mp_tac o CONJUNCT2) >> impl_tac >- simp[] >> disch_then (qx_choosel_then [`nP2`,`L2`] (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  (* 14b *) `nP2 = nP1 /\ L2 = Lc` by (qpat_x_assum `CL_nestContainer _ _ = SOME (nP2,L2)` mp_tac >> simp[]) >> pop_assum SUBST_ALL_TAC >> pop_assum SUBST_ALL_TAC >>
  (* 14c *) `j < LENGTH Lc` by simp[] >>
  (* 14d *) `nP1 = LENGTH (CL_PosTree_key u).ds` by (qpat_x_assum `_ = _ \/ Lc = []` strip_assume_tac >> fs[]) >> pop_assum SUBST_ALL_TAC >>
  (* 15 *) qpat_x_assum `!j'. j' < LENGTH Lc ==> _` (qspec_then `j` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  (* 16 *) `MEM (EL j Lc) ctors` by (qpat_x_assum `!x. MEM x Lc ==> _` irule >> simp[listTheory.MEM_EL] >> qexists_tac `j` >> simp[]) >>
  (* 17 *) qpat_x_assum `!x. MEM x ctors ==> _` (qspec_then `EL j Lc` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  (* 18 *) qspecl_then [`L`,`envI`,`psi`,`mk`,`D`,`ctx`,`cv.levelParams`,`^usT`,`^hiT`,`^dsT`,`^dsaT`,`^grpT`,`m`,`j`,`FST (EL j Lc)`,`SND (EL j Lc)`,`iT`] mp_tac (SPq "CL_Model_crest_read") >> impl_tac >- simp[] >> strip_tac >>
  (* 19 *) `crest' = crest` by (qpat_x_assum `_ = SOME crest'` mp_tac >> qpat_x_assum `_ = SOME crest` mp_tac >> simp[]) >> pop_assum SUBST_ALL_TAC >>
  (* 20 *) `CL_EnvWF envI` by fs[T "CL_Model_EnvModel_def"] >>
  (* 20b *) `CL_ConstWF envI (CL_ConstantInfo_ctorInfo (FST (EL j Lc)) (LENGTH (CL_PosTree_key u).ds) (SND (EL j Lc)) iT)` by (qpat_x_assum `CL_Env_findQ envI (D.ctorName m j) = _` (assume_tac o MATCH_MP (T "CL_Env_findQ_mem")) >> fs[T "CL_EnvWF_def"]) >>
  (* 20c *) pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [T "CL_ConstWF_def", T "CL_ConstantInfo_toConstantVal_def"]) >>
  (* 21 *) `CL_Model_Rules_RulesInputs L envI (FST mk) psi` by (qspecl_then [`L`,`envI`,`mk`,`psi`] mp_tac (SPq "CL_Model_Rules_RulesInputs_ofSem") >> simp[]) >>
  (* 22 *) qspecl_then [`L`,`envI`,`psi`,`mk`,`D`,`ctx`,`cv.levelParams`,`^usT`,`^hiT`,`^dsT`,`^dsaT`,`^grpT`,`^DhT`,`CL_Expr_instantiateLevelParams (FST (EL j Lc)).levelParams ^usT (FST (EL j Lc)).type`,`crest`] mp_tac (SPq "CL_Model_crest_frame") >> impl_tac >- simp[T "CL_Expr_hasFvar_instantiateLevelParams", T "CL_Expr_looseBVarsBounded_instantiateLevelParams"] >> strip_tac >>
  (* 23 *) qpat_x_assum `_.ensureSort _ _ _ = _` (assume_tac o SIMP_RULE (srw_ss()) [T "CL_fueledOps_def"]) >> qpat_x_assum `_.inferType _ _ _ = _` (assume_tac o SIMP_RULE (srw_ss()) [T "CL_fueledOps_def"]) >>
  (* 24 *) qspecl_then [`L`,`envI`,`FST mk`,`psi`,`^hiT + LENGTH ^grpT`,`REVERSE ^gT ++ ^DhT`,`crest`] mp_tac (SPq "CL_Model_CtxOkP_toCtxOk") >> impl_tac >- simp[] >> strip_tac >>
  (* 25 *) qpat_assum `CL_Verify_denote _ _ _ _ crest = SOME _` (fn th => qspecl_then [`L`,`envI`,`FST mk`,`psi`,`FF`,`^hiT + LENGTH ^grpT`,`crest`,`ty`,`u'`,`REVERSE ^gT ++ ^DhT`] (mp_tac o SPEC (rand (rhs (concl th)))) (SPq "CL_Model_gradedTy_of_sort")) >> impl_tac >- simp[] >> strip_tac >>
  (* 26 *) drule (T "CL_Model_posD_tele_closed") >> disch_then drule >> disch_then (fn th => mp_tac (REWRITE_RULE [AND_IMP_INTRO] th)) >> impl_tac >- fs[T "CL_Model_Rules_Frame_def", T "CL_grpNews_def", T "CL_NestCtx_hiAt_def"] >> strip_tac >>
  (* 27 *) qpat_assum `CL_PosD _ _ _ (CL_PosJ_tele _ _ _ _ _ _ _ _) _` (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP (T "CL_posD_tele_open")) >>
  (* 28 *) qexistsl_tac [`FST (EL j Lc)`,`SND (EL j Lc)`,`iT`,`ctors`,`crest`,`ks`,`nds`,`cur`,`ts'`] >> rpt conj_tac >> TRY (simp[] >> NO_TAC) >> TRY (fs[T "CL_Model_Rules_Frame_def"] >> NO_TAC) >> TRY (rpt strip_tac >> res_tac >> NO_TAC) >>
  (* 29 *) rpt (gen_tac ORELSE disch_tac) >>
  (* 30 *) qpat_assum `CL_Model_KeyFit _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [T "CL_Model_KeyFit_def", T "CL_Model_LfpDatum_FrFit_def"]) >>
  (* 31 *) qspecl_then [`L`,`envI`,`psi`,`mk`,`D`,`ctx`,`cv.levelParams`,`^usT`,`^hiT`,`^dsT`,`^dsaT`,`^grpT`,`^DhT`,`sigma`,`Y`] mp_tac (SPq "CL_Model_grpVals_fit") >> impl_tac >- simp[] >> strip_tac >>
  (* 32 *) qspecl_then [`L`,`envI`,`psi`,`mk`,`D`,`ctx`,`cv.levelParams`,`^usT`,`^hiT`,`^dsT`,`^dsaT`,`^grpT`,`Y`,`sigma`] mp_tac (SPq "CL_Model_substE_grp") >> impl_tac >- simp[] >> strip_tac >>
  (* 33 *) qpat_x_assum `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [T "CL_Model_LfpDatum_HFits_def"]) >>
  (* 34 *) qspecl_then [`L`,`envI`,`mk`,`D`,`^psiT`,`^kfT`,`Y`] mp_tac (SPq "CL_Model_frameVals_sat") >> impl_tac >- simp[] >> strip_tac >>
  (* 35 *) qspecl_then [`L`,`REVERSE (D.params ^psiT ++ CL_Model_LfpDatum_holeTys D ^psiT)`,`ab`,`D.fields ^psiT m j`,`CL_Model_LfpDatum_frame L D ^psiT ^kfT Y`,`fs`] mp_tac (SPq "CL_Semantics_FieldsEqOn_spineFit_iff") >> impl_tac >- simp[] >> disch_then (fn th => qpat_assum `CL_Semantics_SpineFit _ _ (D.fields _ _ _) _` (assume_tac o REWRITE_RULE [GSYM th])) >>
  (* 36 *) qspecl_then [`L`,`CL_Model_substTau (LENGTH ^dsT + D.k) (^hiT + LENGTH ^grpT) (CL_Model_grpX L envI (FST mk) psi D ^hiT ^grpT ^dsT (^hiT + LENGTH ^grpT))`,`ab`,`0`,`CL_Semantics_consList ^gvT sigma`,`fs`] mp_tac (SPq "CL_Semantics_spineFit_substTele") >> impl_tac >- simp[] >> disch_then (fn th => qpat_assum `CL_Semantics_substE _ _ _ _ = _` (fn hS => qpat_assum `CL_Semantics_SpineFit _ (CL_Model_LfpDatum_frame _ _ _ _ _) ab _` (fn hsp => assume_tac (EQ_MP (SYM (REWRITE_RULE [hS] th)) hsp)))) >>
  (* 37 *) qspecl_then [`L`,`^gT`,`^gvT`,`^DhT`,`sigma`] mp_tac (SPq "CL_Model_sat_of_spineFit") >> impl_tac >- simp[] >> strip_tac >>
  (* 38 *) qpat_assum `CL_Verify_denote _ _ _ _ crest = SOME _` (fn th => let val ca = rand (rhs (concl th)) in qspecl_then [`L`,`envI`,`FST mk`,`psi`,`ctx`,`FF`,`REVERSE (CL_grpNews ^usT ^dsT ^hiT ^grpT) ++ CL_PosTree_anc u`,`^hiT + LENGTH ^grpT`,`SND (EL j Lc)`,`crest`,`ks`,`nds`,`cur`,`ts'`,`REVERSE ^gT ++ ^DhT`] (mp_tac o SPECL [ca, rand (rator ca), rand ca]) (SPq "CL_Model_posD_tele_fieldMem") end) >> disch_then (qspecl_then [`CL_Semantics_consList ^gvT sigma`,`fs`] mp_tac) >>
  (* 38b *) impl_tac >- (simp[T "CL_Model_substTele_length"] >> rpt strip_tac >> res_tac) >>
  (* 39 *) strip_tac >> simp[]
QED
