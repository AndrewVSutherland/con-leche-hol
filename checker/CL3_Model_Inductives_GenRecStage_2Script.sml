Theory CL3_Model_Inductives_GenRecStage_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env
  CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_BlockRec CLT3_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Name
  CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps CLT_Kernel_Level CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Inductives_BlockShape_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_GenRecStage_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genRecStage_classFeR_ok:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvGs cs fe)
Proof
  `!rs p i fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p i rs fe)` by
    (Induct >> simp [CL_consBlockRecsBareF_def] >>
     Cases >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]) >>
  simp [CL_classFeR_def]
QED

Theorem genRecStage_oEL_map_zip:
  !i xs ys x y f. oEL i xs = SOME x /\ oEL i ys = SOME y ==>
    oEL i (MAP f (ZIP (xs,ys))) = SOME (f (x,y))
Proof
  Induct >> Cases >> Cases >> simp [oEL_def, ZIP_def] >> metis_tac []
QED

Theorem genRecStage_genCvRus_at:
  !i cvs cs cv c Ms u.
    oEL i cvs = SOME cv /\ oEL i cs = SOME c ==>
    oEL i (CL_Model_genCvRus cvs cs Ms u) =
      SOME (cv, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx, u)
Proof
  rpt gen_tac >>
  qspecl_then [`i`, `cvs`, `cs`, `cv`, `c`,
    `\q. (FST q, (CL_List_getD Ms (SND q) CL_instInhabitedTargetMajor).nIdx, u)`]
    mp_tac genRecStage_oEL_map_zip >>
  simp [CL_Model_genCvRus_def]
QED

Theorem genRecStage_rules_at:
  !mode fuel env p Ms cvGs cs g recOf out.
    CL_classRecsRulesOk_CheckM (CL_fueledOps mode fuel) (CL_mkFEnv env)
      (CL_classFeR p Ms cvGs cs (CL_mkFEnv env)) g recOf cvGs cs = CL_Except_ok out ==>
    !i cvG c. oEL i cvGs = SOME cvG ==> oEL i cs = SOME c ==>
      ?rhss. oEL i out = SOME (cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) /\
      CL_classRulesOk_CheckM (CL_fueledOps mode fuel) (CL_mkFEnv env)
        (CL_classFeR p Ms cvGs cs (CL_mkFEnv env)) g recOf cvG c
        (CL_List_getD g.ctors c []) = CL_Except_ok rhss
Proof
  rpt gen_tac >>
  qspecl_then [`mode`, `CL_mkFEnv env`] mp_tac CL_classRecsRulesOk_run >>
  rewrite_tac [CL_FEnv_ok_mkFEnv, boolTheory.IMP_CLAUSES] >>
  disch_then (qspec_then `CL_classFeR p Ms cvGs cs (CL_mkFEnv env)` mp_tac) >>
  `CL_FEnv_ok (CL_classFeR p Ms cvGs cs (CL_mkFEnv env))` by
    simp [genRecStage_classFeR_ok, CL_FEnv_ok_mkFEnv] >>
  disch_then (drule_then (qspecl_then [`g`, `recOf`, `fuel`, `cvGs`, `cs`, `out`] mp_tac)) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.genRecRun_at  Model_Inductives_GenRecStage.lean:226 *)
Theorem CL_Model_genRecRun_at:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(i:num) (rc:CL_RecShape).
       oEL i p.recs = SOME rc ==>
       (?(c:num) (cvG:CL_ConstantVal) (rhss:CL_Expr list).
          oEL i ((FST (SND R))).recCls = SOME c /\
          oEL i (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) = SOME cvG /\
          (?(gty:CL_Expr). CL_ClassRecTyRun CL_CheckMode_verified FF (CL_mkFEnv envC) (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (CL_BlockShape_k p) rc c cvG gty /\ T) /\
          oEL i out = SOME (cvG, (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor, rhss)) /\
          CL_classRulesOk_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv envC)
            (CL_classFeR p (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ((FST (SND R))).recCls (CL_mkFEnv envC))
            (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R)
            (CL_classRecOf ((FST (SND R))).recCls (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))) cvG c (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) c []) = CL_Except_ok rhss /\
          oEL i (CL_Model_genCvRus (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ((FST (SND R))).recCls (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (CL_structElimLevel p.elim p.large)) =
            SOME (cvG, ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor).nIdx, (CL_structElimLevel p.elim p.large)))))
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_GenRecRun_def, CL_GenRecRun_g_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule (MATCH_MP (SPEC_ALL CL_classRecTysOk_run)
    (SPEC_ALL CL_FEnv_ok_mkFEnv)) >> strip_tac >>
  last_x_assum (qspecl_then [`i`, `rc`] mp_tac) >> simp [] >> strip_tac >>
  drule_then (qspecl_then [`i`, `cvG`, `c`] mp_tac) genRecStage_rules_at >>
  simp [CL_genRecGen_def] >> strip_tac >>
  qexists_tac `rhss` >>
  simp [CL_genRecGen_def] >>
  conj_tac >- (qexists_tac `x` >> gvs [CL_genRecGen_def]) >>
  irule genRecStage_genCvRus_at >> simp []
QED

(* Lean: ConLeche.Model.genRecRun_small  Model_Inductives_GenRecStage.lean:252 *)
Theorem CL_Model_genRecRun_small:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    p.large ==> CL_blockLargeElimAllowed p F
Proof
  rw [CL_GenRecRun_def] >> metis_tac [CL_blockLargeElimAllowed_plain]
QED

Theorem genRecStage_scoped_pre_length:
  CL_ClassGenScoped g ==> LENGTH g.pre = g.nP + LENGTH g.slots
Proof
  disch_tac >> drule CL_ClassGen_prefixBinders_scoped >>
  disch_then (qspec_then `g.pre` mp_tac) >> fs [CL_ClassGenScoped_def]
QED

Theorem genRecStage_ty_shape:
  CL_ClassGenScoped g /\ CL_ClassRecTyRun mode fuel fe g k rc c cvG gty ==>
  rc.rP = LENGTH g.pre /\
  (?Y B. cvG.type = CL_closeTelescope (g.pre ++ Y) 0 B)
Proof
  strip_tac >> drule genRecStage_scoped_pre_length >>
  fs [CL_ClassRecTyRun_def] >> strip_tac >>
  drule CL_Model_classGenRecTy_prefix_plain >>
  disch_then drule >> simp []
QED

(* Lean: ConLeche.Model.genRecTy_shape  Model_Inductives_GenRecStage.lean:263 *)
Theorem CL_Model_genRecTy_shape:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
    (!(c:num) (rc:CL_RecShape) (cvG:CL_ConstantVal) (gty:CL_Expr).
       CL_ClassRecTyRun CL_CheckMode_verified FF (CL_mkFEnv envC) (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (CL_BlockShape_k p) rc c cvG gty ==>
       rc.rP = LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) /\
       (?(Y:CL_Expr list) (B:CL_Expr). cvG.type = CL_closeTelescope ((FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ++ Y) 0 B))
Proof
  rpt strip_tac >>
  drule_all genRecStage_ty_shape >>
  simp [CL_GenRecRun_g_def, CL_genRecGen_def]
QED

Theorem genRecStage_sort_self:
  CL_inferTypeCore CL_CheckMode_verified F env fuel d e = CL_Except_ok r ==>
  CL_isDefEqCore CL_CheckMode_verified F env fuel d a a = CL_Except_ok T
Proof
  strip_tac >> drule CL_Model_inferTypeCore_pos >> Cases_on `fuel` >>
  simp [ADD1, CL_Model_isDefEqCore_self]
QED

Theorem genRecStage_make_ty:
  !p g env fuel i rc c cvG gty slot.
    CL_ClassGenScoped g /\ g.nP = p.nP /\
    g.elim = CL_structElimLevel p.elim p.large /\
    (p.large ==> CL_blockLargeElimAllowed p F) /\
    oEL i p.recs = SOME rc /\
    CL_ClassRead_motiveSlot (<|slots := g.slots; recCls := []|> : CL_ClassRead) c = SOME slot /\
    CL_ClassRecTyRun CL_CheckMode_verified fuel (CL_mkFEnv env) g
      (CL_BlockShape_k p) rc c cvG gty ==>
    ?fvs concl maj sty cv0. CL_RecTyGen CL_CheckMode_verified fuel env p F i rc cvG
      (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx g.elim fvs concl maj sty cv0
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac genRecStage_scoped_pre_length >>
  drule_then strip_assume_tac CL_recShape_at >>
  fs [CL_ClassRecTyRun_def] >>
  drule_then assume_tac CL_classConstOk_checked >>
  drule_then strip_assume_tac CL_classConstOk_inv >>
  qpat_x_assum `cvG = _` SUBST_ALL_TAC >> fs [] >>
  drule_all_then strip_assume_tac CL_Model_classGenRecTy_conclSort_plain >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  qexistsl_tac [`fvs`, `oo`, `EL rc.mI fvs`, `CL_Expr_sort g.elim`,
    `<| name := rc.cvR.name; levelParams := rc.cvR.levelParams; type := gty |> : CL_ConstantVal`] >>
  gvs [CL_RecTyGen_def, oEL_EQ_EL] >>
  Cases_on `p.large` >> gvs [CL_structElimLevel_def] >>
  metis_tac [genRecStage_sort_self]
QED

(* Lean: ConLeche.Model.genRecTy_run  Model_Inductives_GenRecStage.lean:280 *)
Theorem CL_Model_genRecTy_run:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
    (!(i:num) (c:num) (rc:CL_RecShape) (cvG:CL_ConstantVal).
       oEL i p.recs = SOME rc ==>
       oEL i ((FST (SND R))).recCls = SOME c ==>
       (!(gty:CL_Expr).
          CL_ClassRecTyRun CL_CheckMode_verified FF (CL_mkFEnv envC) (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (CL_BlockShape_k p) rc c cvG gty ==>
          rc.rP = LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) /\
          (?(Y:CL_Expr list) (B:CL_Expr). cvG.type = CL_closeTelescope ((FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ++ Y) 0 B) /\
          (?(fvs:CL_Expr list) (concl:CL_Expr) (maj:CL_Expr) (sty:CL_Expr) (cv0:CL_ConstantVal).
             CL_RecTyGen CL_CheckMode_verified FF envC p F i rc cvG
               (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor).nIdx (CL_structElimLevel p.elim p.large) fvs concl maj sty cv0 /\ T)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
    conj_tac >- ACCEPT_TAC (CONJUNCT2 th)) CL_Model_genRecTy_shape >>
  drule_then assume_tac CL_Model_genRecRun_small >>
  fs [CL_GenRecRun_def, CL_GenRecRun_g_def] >>
  drule CL_classRead_recCls_motive >>
  disch_then (qspec_then `c` mp_tac) >>
  (impl_tac >- metis_tac [oEL_EQ_EL, EL_MEM]) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `CL_ClassGenScoped gg` >>
  `gg.nP = p.nP` by simp [Abbr `gg`, CL_genRecGen_def] >>
  `gg.elim = CL_structElimLevel p.elim p.large` by simp [Abbr `gg`, CL_genRecGen_def] >>
  `CL_ClassRead_motiveSlot (<|slots := gg.slots; recCls := []|> : CL_ClassRead) c = SOME s` by
    simp [Abbr `gg`, CL_genRecGen_def] >>
  drule_all genRecStage_make_ty >> simp [Abbr `gg`, CL_genRecGen_def]
QED
