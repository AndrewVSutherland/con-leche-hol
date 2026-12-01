Theory CL3_Verify_Cached_GenRecC_32
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Kernel_Level CL3_Verify_Inductives_StreamRecsInv_1
  CL3_Verify_Inductives_StreamRecsInv_2 CL3_Kernel_Inductives_StreamRecs_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Inductives_TargetAuxFire_6 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3
  CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6
  CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8 CL3_Kernel_CheckerBase_1
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27
  CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30
  CL3_Verify_Cached_GenRecC_31
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stream_mem_oEL[local]:
  MEM x xs <=> ?i. oEL i xs = SOME x
Proof
  simp [MEM_EL, oEL_EQ_EL]
QED

Theorem stream_oEL_MAP[local]:
  oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

Theorem stream_same_header[local]:
  (g:CL_ConstantVal) = <| name := rc.name; levelParams := rc.levelParams; type := g.type |> ==>
  <| name := g.name; levelParams := g.levelParams; type := rc.type |> = rc /\
  g.levelParams = rc.levelParams
Proof
  strip_tac >>
  `g.name = rc.name /\ g.levelParams = rc.levelParams` by
    (pop_assum (fn th =>
       mp_tac (AP_TERM ``\c:CL_ConstantVal. (c.name,c.levelParams)`` th)) >> simp []) >>
  simp [CL_ConstantVal_component_equality]
QED

Theorem stream_rec_indices[local]:
  oEL i p.recs = SOME rc ==>
  CL_BlockShape_majorIdxAt p i = rc.mI /\ CL_BlockShape_rulePrefixAt p i = rc.rP
Proof
  simp [CL_BlockShape_majorIdxAt_def, CL_BlockShape_rulePrefixAt_def,
        CL_List_getD_def, CL_Option_getD_def]
QED

Theorem stream_get_generated[local]:
  oEL i rs = SOME r /\ LENGTH rs = LENGTH gs ==> ?g. oEL i gs = SOME g
Proof
  rw [oEL_EQ_EL] >> qexists_tac `EL i gs` >> simp []
QED

val stream_ops_fenv =
  fn th => MATCH_MP (Q.SPECL [`CL_fueledOps mode fuel`, `CL_mkFEnv env`] th) CL_FEnv_ok_mkFEnv;

val stream_row_header =
  qpat_assum `!i rc oo. oEL i p.recs = SOME rc ==> oEL i out = SOME oo ==> FST oo = _`
    (qspecl_then [`i`,`rc`,`g`] mp_tac) >>
  simp [] >> disch_then (strip_assume_tac o MATCH_MP stream_same_header);

val stream_row_check =
  qpat_assum `!i rc gg. oEL i p.recs = SOME rc ==> oEL i out = SOME gg ==>
                CL_streamRecCheck_CheckM _ _ rc gg = CL_Except_ok ()`
    (qspecl_then [`i`,`rc`,`g`] mp_tac) >>
  simp [] >> disch_then (strip_assume_tac o MATCH_MP (stream_ops_fenv CL_streamRecCheck_inv));

val stream_row_rules = stream_row_check >>
  drule (stream_ops_fenv CL_streamRecCompare_inv) >> disch_then (assume_tac o CONJUNCT2) >>
  drule (stream_ops_fenv CL_streamRulesCheck_inv) >> strip_tac;

(* Lean: ConLeche.Cached.streamRecs_recsWF  Verify_Cached_GenRecC.lean:1270 *)
Theorem CL_Cached_streamRecs_recsWF:
  !(mode:CL_CheckMode) (env2:CL_Env).
    CL_EnvWF env2 ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num) (F':num).
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       LENGTH params = p.nP ==>
       (!(M:CL_TargetMajor). MEM M Ms0 ==> CL_ClassOutParams p.nP M) ==>
       CL_streamRecsCheck_CheckM (CL_fueledOps mode F') (CL_mkFEnv (CL_consBlockRecsT p 0 out env2)) p.recs
         out =
         CL_Except_ok () ==>
       CL_EnvWF (CL_consBlockRecsT p 0 (CL_streamRecs p.recs out) env2))
Proof
  rpt strip_tac >>
  drule_all CL_Cached_genRecCheck_outFacts >> strip_tac >>
  drule (MATCH_MP (Q.SPECL [`mode`, `CL_mkFEnv env2`] CL_Cached_genRecCheck_outCv)
                  CL_FEnv_ok_mkFEnv) >> simp [LET_THM] >> strip_tac >>
  drule (MATCH_MP (Q.SPECL [`mode`, `CL_mkFEnv env2`] CL_genRecCheck_run)
                  CL_FEnv_ok_mkFEnv) >> simp [] >> strip_tac >>
  drule (MATCH_MP (Q.SPECL [`mode`, `FF`, `CL_mkFEnv env2`] CL_genStageRuleBinds)
                  CL_FEnv_ok_mkFEnv) >> strip_tac >>
  qpat_assum `CL_GenStageRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (fn th => MAP_EVERY assume_tac (List.take (CONJUNCTS (REWRITE_RULE [CL_GenStageRun_def] th), 2))) >>
  drule CL_Cached_classStreamRecs_typeWF >> strip_tac >>
  drule (stream_ops_fenv CL_streamRecsCheck_inv) >> disch_then (assume_tac o CONJUNCT2) >>
  `MAP (\t. (FST t).name) (CL_streamRecs p.recs out) = MAP (\t. (FST t).name) out`
    by simp [CL_streamRecs_map_name] >>
  qabbrev_tac `stored = CL_streamRecs p.recs out` >>
  `!e. CL_Expr_constsResolve (CL_consBlockRecsT p 0 out env2) e ==>
       CL_Expr_constsResolve (CL_consBlockRecsBare p 0 (MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) stored) env2) e`
    by (match_mp_tac CL_Expr_constsResolve_of_find >>
        mp_tac (Q.SPECL [`p`, `0`, `out`, `MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) stored`,
                         `env2`, `env2`] CL_isSome_consBlockRecsT_bare) >>
        simp [MAP_MAP_o, combinTheory.o_DEF] >>
        disch_then match_mp_tac >> FIRST_ASSUM (ACCEPT_TAC o SYM)) >>
  `!e. CL_Expr_constsResolve (CL_consBlockRecsBare p 0 (MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) out) env2) e ==>
       CL_Expr_constsResolve (CL_consBlockRecsBare p 0 (MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) stored) env2) e`
    by (match_mp_tac CL_Expr_constsResolve_of_find >>
        mp_tac (Q.SPECL [`p`, `0`, `MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) out`, `MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t,(FST (SND t)).nIdx)) stored`,
                         `env2`, `env2`] CL_isSome_consBlockRecsBare_bare) >>
        simp [MAP_MAP_o, combinTheory.o_DEF] >>
        disch_then match_mp_tac >> FIRST_ASSUM (ACCEPT_TAC o SYM)) >>
  irule CL_Cached_envWF_consBlockRecsT >>
  asm_rewrite_tac [] >> rpt conj_tac
  >-
   (rpt (gen_tac ORELSE disch_tac) >> fs [Abbr `stored`] >>
    drule CL_streamRecs_getElemQ >> simp [LET_THM] >> strip_tac >>
    qpat_x_assum `t = _` SUBST_ALL_TAC >> fs [stream_oEL_MAP] >>
    Cases_on `oEL j rc.rules` >> fs [] >> rename1 `oEL j rc.rules = SOME r` >>
    stream_row_rules >>
    `?gk. oEL j (SND (SND g)) = SOME gk` by metis_tac [stream_get_generated] >>
    `r.nfields = SND ctor` by (drule CL_streamRulesShape_inv >> disch_then irule >> metis_tac []) >>
    `oEL i (CL_tgtRs out) = SOME (FST g,(SND (SND g),((FST (SND g)).nIdx,(FST (SND g)).ctors)))`
      by simp [CL_tgtRs_def, stream_oEL_MAP] >>
    qpat_assum `!j r i ctor rhs. oEL j (CL_tgtRs out) = SOME r /\ _ ==> _`
      (qspecl_then [`i`, `(FST g,(SND (SND g),((FST (SND g)).nIdx,(FST (SND g)).ctors)))`,
                    `j`, `ctor`, `gk`] mp_tac) >>
    simp [] >> strip_tac >>
    drule stream_rec_indices >> strip_tac >>
    qpat_assum `!i r gi. oEL i rc.rules = SOME r ==> _`
      (qspecl_then [`j`, `r`, `gk`] mp_tac) >> simp [])
  >-
   (rpt (gen_tac ORELSE disch_tac) >> fs [Abbr `stored`] >>
    drule CL_streamRecs_getElemQ >> simp [LET_THM] >> strip_tac >>
    qpat_x_assum `t = _` SUBST_ALL_TAC >> fs [] >>
    stream_row_header >>
    drule stream_rec_indices >> strip_tac >>
    qpat_assum `!i t. oEL i out = SOME t ==> _`
      (qspecl_then [`i`, `g`] (fn th =>
        FIRST_ASSUM (fn ht => FIRST_ASSUM (fn hm =>
          strip_assume_tac (REWRITE_RULE [CL_NestedRead_def] (MP (MP th ht) hm)))))) >>
    stream_row_check >>
    qpat_x_assum `CL_streamNestedOk _ _ _ _` mp_tac >>
    simp [CL_generatedFire_def, CL_auxRuleFire_def] >>
    disch_then (strip_assume_tac o MATCH_MP CL_streamNestedOk_read) >>
    fs [CL_NestedRead_def] >> metis_tac [])
  >-
   (gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [stream_mem_oEL]) >>
    fs [Abbr `stored`] >>
    drule CL_streamRecs_getElemQ >> simp [LET_THM] >> strip_tac >>
    qpat_x_assum `t = _` SUBST_ALL_TAC >>
    stream_row_header >>
    simp [] >> irule CL_litShapeAt_of_reservedRec >>
    drule CL_Cached_targetRecPins_unreserved >>
    simp [stream_mem_oEL] >> metis_tac [])
  >-
   (gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [stream_mem_oEL]) >>
    fs [Abbr `stored`] >>
    drule CL_streamRecs_getElemQ >> simp [LET_THM] >> strip_tac >>
    qpat_x_assum `t = _` SUBST_ALL_TAC >>
    stream_row_header >>
    `MEM rc p.recs` by metis_tac [stream_mem_oEL] >>
    `MEM g out` by metis_tac [stream_mem_oEL] >>
    qpat_assum `!rc. MEM rc p.recs ==> _`
      (qspec_then `rc` (fn th => FIRST_ASSUM (strip_assume_tac o MP th))) >>
    qpat_assum `!t. MEM t out ==> _`
      (qspec_then `g` (fn th => FIRST_ASSUM (strip_assume_tac o MP th))) >>
    simp [] >> gen_tac >> disch_tac >>
    qpat_x_assum `MEM rhs (MAP _ rc.rules)` (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
    rename1 `MEM r rc.rules` >> qpat_x_assum `rhs = _` SUBST_ALL_TAC >>
    `?k. oEL k rc.rules = SOME r` by metis_tac [stream_mem_oEL] >>
    stream_row_rules >>
    `?gk. oEL k (SND (SND g)) = SOME gk` by metis_tac [stream_get_generated] >>
    qpat_assum `!i r gi. oEL i rc.rules = SOME r ==> _`
      (qspecl_then [`k`, `r`, `gk`] (fn th =>
        FIRST_ASSUM (fn hr => FIRST_ASSUM (fn hg =>
          strip_assume_tac (CONJUNCT2 (MP (MP th hr) hg)))))) >-
     (`MEM gk (SND (SND g))` by metis_tac [stream_mem_oEL] >>
      qpat_assum `!rhs. MEM rhs (SND (SND g)) ==> _` (qspec_then `gk` mp_tac) >>
      simp [] >> metis_tac []) >>
    qpat_assum `CL_ruleAgree_CheckM _ _ _ _ _ _ _ = CL_Except_ok ()`
      (fn th =>
        MAP_EVERY assume_tac (List.take (CONJUNCTS (REWRITE_RULE [CL_constsResolveF_eq]
          (MATCH_MP (stream_ops_fenv CL_ruleAgree_inv) th)), 5))) >>
    fs [] >>
    qpat_assum `(FST g).levelParams = rc.cvR.levelParams`
      (fn th => ONCE_REWRITE_TAC [SYM th]) >>
    FIRST_ASSUM ACCEPT_TAC)
QED
