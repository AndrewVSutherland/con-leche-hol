Theory CL3_Verify_Cached_GenRecC_30
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2 CL3_Verify_Inductives_TargetAuxFire_3
  CL3_Verify_Inductives_TargetAuxFire_4 CL3_Verify_Inductives_TargetAuxFire_5
  CL3_Verify_Inductives_TargetAuxFire_6 CL3_Kernel_DeclCheck_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2
  CL3_Verify_CheckerF_3 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16
  CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19
  CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22
  CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25
  CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28
  CL3_Verify_Cached_GenRecC_29
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genRec_oEL_zip[local]:
  !i (xs:'a list) (ys:'b list) x y.
    oEL i xs = SOME x /\ oEL i ys = SOME y ==>
    oEL i (ZIP (xs,ys)) = SOME (x,y)
Proof
  Induct >> Cases_on `xs` >> Cases_on `ys` >>
  simp [oEL_def, ZIP] >> metis_tac []
QED

Theorem genRec_map_zip[local]:
  !out xs ys f g.
    LENGTH out = MIN (LENGTH xs) (LENGTH ys) /\
    (!i t. oEL i out = SOME t ==>
       ?x y. oEL i xs = SOME x /\ oEL i ys = SOME y /\ f t = g (x,y)) ==>
    MAP f out = MAP g (ZIP (xs,ys))
Proof
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [LIST_EQ_REWRITE, LENGTH_MAP, LENGTH_ZIP_MIN] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_tac >> rename1 `i < LENGTH out` >>
  `oEL i out = SOME (EL i out)` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!i t. oEL i out = SOME t ==> _` (drule_then strip_assume_tac) >>
  `i < LENGTH (ZIP (xs,ys)) /\ EL i (ZIP (xs,ys)) = (x,y)` by
    metis_tac [genRec_oEL_zip, oEL_EQ_EL] >>
  simp [EL_MAP]
QED

Theorem genRec_mem_oEL[local]:
  !t ts. MEM t ts ==> ?i. oEL i ts = SOME t
Proof
  simp [MEM_EL, oEL_EQ_EL]
QED


(* Lean: ConLeche.Cached.genRecCheck_outFacts  Verify_Cached_GenRecC.lean:1084 *)
Theorem CL_Cached_genRecCheck_outFacts:
  !(mode:CL_CheckMode) (env2:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
    CL_genRecCheck_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) p nestedBit params tbl rd Ms0 block =
      CL_Except_ok out ==>
    LENGTH params = p.nP ==>
    (!(M:CL_TargetMajor). MEM M Ms0 ==> CL_ClassOutParams p.nP M) ==>
    (!(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       MEM t out ==>
       ~CL_Expr_hasFvar (FST t).type /\
       CL_Expr_allLevelParamsDefined (FST t).levelParams (FST t).type /\
       CL_Expr_constsResolve env2 (FST t).type /\
       CL_Expr_looseBVarsBounded 0 (FST t).type /\
       (!(rhs:CL_Expr).
          MEM rhs (SND (SND t)) ==>
          ~CL_Expr_hasFvar rhs /\
          CL_Expr_allLevelParamsDefined (FST t).levelParams rhs /\
          CL_Expr_constsResolve
            (CL_consBlockRecsBare p 0
               (MAP (\(t1:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t1, (FST (SND t1)).nIdx))
                  out)
               env2)
            rhs /\
          CL_Expr_looseBVarsBounded 0 rhs)) /\
    (!(i:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i out = SOME t ==>
       (FST (SND t)).member = NONE ==>
       CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env2 x) (FST t).levelParams (FST t).type
         (CL_BlockShape_majorIdxAt p i)
         (CL_BlockShape_rulePrefixAt p i)
         (FST (SND t)).nPc
         (FST (SND t)).lvls
         (MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt p i) 0) (FST (SND t)).ds))
Proof
  rpt gen_tac >> rpt disch_tac >>
  `CL_FEnv_ok (CL_mkFEnv env2)` by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_genRecCheck_run >> simp [] >>
  disch_then (qx_choose_then `stage` assume_tac) >>
  reverse conj_tac >- metis_tac [CL_genStage_nestedRead] >>
  PairCases_on `stage` >>
  fs [CL_GenStageRun_def] >>
  qabbrev_tac `g = CL_genRecGen p params stage1 stage3 rd stage2 stage4` >>
  qabbrev_tac `feR = CL_classFeR p stage1 stage5 rd.recCls (CL_mkFEnv env2)` >>
  `CL_FEnv_ok feR` by
    simp [Abbr `feR`, CL_Cached_classFeR_mkFEnv, CL_FEnv_ok_mkFEnv] >>
  `(g:CL_ClassGen).cls = stage1 /\ g.ctors = stage2` by
    simp [Abbr `g`, CL_genRecGen_def] >>
  drule_all CL_classRecTysOk_run >> strip_tac >>
  drule_all CL_classRecsRulesOk_run >> strip_tac >>
  `!i (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
     oEL i out = SOME t ==>
     ?c cvG rhss.
       oEL i rd.recCls = SOME c /\ oEL i stage5 = SOME cvG /\
       t = (cvG,(CL_List_getD stage1 c CL_instInhabitedTargetMajor,rhss)) /\
       CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) cvG = CL_Except_ok () /\
       CL_classRulesOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) feR g
         (CL_classRecOf rd.recCls stage5) cvG c (CL_List_getD stage2 c []) = CL_Except_ok rhss` by
    (rpt strip_tac >>
     `i < LENGTH p.recs` by (fs [oEL_EQ_EL, MIN_DEF] >> decide_tac) >>
     `oEL i p.recs = SOME (EL i p.recs)` by simp [oEL_EQ_EL] >>
     qpat_x_assum `!j rc. oEL j p.recs = _ ==> _`
       (drule_then strip_assume_tac) >>
     qpat_x_assum `!j cv c. oEL j stage5 = _ ==> _`
       (drule_all_then strip_assume_tac) >>
     fs [CL_ClassRecTyRun_def] >> metis_tac [optionTheory.SOME_11]) >>
  `MAP (\t. (FST t,(FST (SND t)).nIdx)) out =
     MAP (\x. let (cv,c) = x in (cv,(CL_List_getD stage1 c CL_instInhabitedTargetMajor).nIdx))
       (ZIP (stage5, rd.recCls))` by
    (match_mp_tac genRec_map_zip >> simp [] >>
     rpt gen_tac >> disch_tac >>
     qpat_x_assum `!i t. oEL i out = SOME t ==> _` (drule_then strip_assume_tac) >>
     qexists_tac `c` >> gvs []) >>
  `feR = CL_mkFEnv (CL_consBlockRecsBare p 0
            (MAP (\t. (FST t,(FST (SND t)).nIdx)) out) env2)` by
    (simp [Abbr `feR`, CL_Cached_classFeR_mkFEnv, CL_Cached_ruleEnv_def] >>
     qpat_x_assum `MAP _ out = MAP _ (ZIP _)` (fn th => ONCE_REWRITE_TAC [GSYM th])) >>
  gen_tac >> disch_tac >>
  drule_then strip_assume_tac genRec_mem_oEL >>
  qpat_x_assum `!i t. oEL i out = SOME t ==> _` (drule_then strip_assume_tac) >>
  drule_then strip_assume_tac CL_classConstOk_typeWF >>
  drule_all CL_classRulesOk_run >> strip_tac >>
  simp [] >> gen_tac >> disch_tac >>
  qpat_x_assum `MEM _ rhss` (mp_tac o MATCH_MP genRec_mem_oEL) >>
  disch_then (qx_choose_then `j` assume_tac) >>
  `oEL j (CL_List_getD stage2 c []) = SOME (EL j (CL_List_getD stage2 c []))` by
    (qpat_x_assum `oEL j rhss = SOME _` (mp_tac o REWRITE_RULE [oEL_EQ_EL]) >>
     simp [oEL_EQ_EL]) >>
  qpat_x_assum `!j x. oEL j (CL_List_getD stage2 c []) = SOME x ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `CL_ClassRuleRun _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `oEL j rhss = SOME rhs` (fn th =>
    qpat_x_assum `oEL j rhss = SOME _` (mp_tac o REWRITE_RULE [th])) >>
  simp [CL_ClassRuleRun_def, CL_constsResolveF_eq] >>
  rpt strip_tac >> gvs [CL_constsResolveF_eq]
QED
