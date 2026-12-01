Theory CL3_Model_Inductives_GenRecStage_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_FEnv CLT3_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_Inductives_BlockRec CLT3_Kernel_CheckerBase
  CL_Kernel_Expr_1 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Verify_Inductives_ClassGenSyntax_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_TypeChecker_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Level_1
  CL3_Kernel_Inductives_BlockShape_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Extend_Inversions_1
  CLT_Prelude CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_GenRecStage_1 CL3_Model_Inductives_GenRecStage_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem rs_oEL_map:
  !f xs i. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

Theorem rs_oEL_zip:
  !i xs ys x y. oEL i xs = SOME x /\ oEL i ys = SOME y ==>
    oEL i (ZIP (xs,ys)) = SOME (x,y)
Proof
  Induct >> Cases_on `xs` >> Cases_on `ys` >> simp [oEL_def]
QED

Theorem rs_oEL_ext:
  !xs ys. (!i. oEL i xs = oEL i ys) ==> xs = ys
Proof
  rpt strip_tac
  >> `LENGTH xs = LENGTH ys` by
       (Cases_on `LENGTH xs < LENGTH ys`
        >- (first_x_assum (qspec_then `LENGTH xs` mp_tac) >> simp [oEL_THM])
        >> Cases_on `LENGTH ys < LENGTH xs`
        >- (first_x_assum (qspec_then `LENGTH ys` mp_tac) >> simp [oEL_THM])
        >> decide_tac)
  >> simp [LIST_EQ_REWRITE] >> rpt strip_tac
  >> first_x_assum (qspec_then `x` mp_tac) >> fs [oEL_THM]
QED

Theorem rs_open:
  ?fvs oo. CL_openPisAtFvars (LENGTH pre) (CL_closeTelescope (pre ++ ys) 0 b) 0 = SOME (fvs,oo)
Proof
  irule CL_SameDoms_open_isSome >> simp [CL_SameDoms_closeTelescope_append]
QED

Theorem rs_prefix:
  (!i cv. oEL i cvs = SOME cv ==>
     CL_BlockShape_rulePrefixAt p i = LENGTH pre /\
     ?ys b. cv.type = CL_closeTelescope (pre ++ ys) 0 b) ==>
  CL_RecPrefixSame p cvs
Proof
  disch_tac >> PURE_REWRITE_TAC [CL_RecPrefixSame_def] >> rpt strip_tac
  >> qpat_assum `!i cv. _` (mp_tac o Q.SPECL [`0`,`cv0`]) >> simp [] >> strip_tac
  >> qspecl_then [`pre`,`ys`,`b`] strip_assume_tac (GENL [``pre:CL_Expr list``,``ys:CL_Expr list``,``b:CL_Expr``] rs_open)
  >> qexistsl_tac [`fvs`,`oo`] >> simp [] >> rpt strip_tac
  >> qpat_assum `!i cv. _` (mp_tac o Q.SPECL [`i`,`cv`]) >> simp [] >> strip_tac
  >> qspecl_then [`pre`,`ys'`,`b'`] strip_assume_tac (GENL [``pre:CL_Expr list``,``ys:CL_Expr list``,``b:CL_Expr``] rs_open)
  >> qexistsl_tac [`fvs'`,`oo'`] >> simp []
  >> metis_tac [CL_SameDoms_open, CL_SameDoms_closeTelescope_append]
QED

Theorem rs_rule_out:
  !mode FF feT envR g recOf cv c xs rhss.
    CL_FEnv_ok feT ==>
    CL_classRulesOk_CheckM (CL_fueledOps mode FF) feT (CL_mkFEnv envR)
      g recOf cv c xs = CL_Except_ok rhss ==>
    !i rhs. oEL i rhss = SOME rhs ==> CL_RuleOutOk mode FF envR cv rhs
Proof
  rpt gen_tac >> disch_tac >> disch_tac
  >> mp_tac (Q.SPECL [`mode`,`feT`] CL_classRulesOk_run)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then `CL_mkFEnv envR` mp_tac)
  >> simp [CL_FEnv_ok_mkFEnv]
  >> disch_then (qspecl_then [`g`,`recOf`,`cv`,`c`,`FF`,`xs`,`rhss`] mp_tac)
  >> simp [] >> strip_tac >> rpt gen_tac >> disch_tac
  >> `?x. oEL i xs = SOME x` by fs [oEL_EQ_EL]
  >> qpat_assum `!j x. oEL j xs = SOME x ==> _` (drule_then strip_assume_tac)
  >> gvs [CL_ClassRuleRun_def]
  >> simp [CL_RuleOutOk_def, CL_constsResolveF_eq, CL_mkFEnv_env, CL_fueledOps_inferType]
  >> metis_tac [CL_constsResolveF_eq, CL_mkFEnv_env, CL_fueledOps_inferType]
QED

(* Lean: ConLeche.Model.recStage_of_gen  Model_Inductives_GenRecStage.lean:332 *)
Theorem CL_Model_recStage_of_gen:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
    CL_RecStageG CL_CheckMode_verified FF envC p (CL_tgtRs out)
Proof
  rpt gen_tac >> strip_tac >> strip_tac
  >> `CL_FEnv_ok (CL_mkFEnv envC)` by simp [CL_FEnv_ok_mkFEnv]
  >> mp_tac (Q.SPECL [`CL_CheckMode_verified`, `FF`, `CL_mkFEnv env1`, `env1`,
                        `CL_mkFEnv envC`, `p`, `nb`, `pos`, `block`, `out`, `R`] CL_genRuleBinds)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> mp_tac (Q.SPECL [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] CL_Model_genRecRun_small)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> mp_tac (Q.SPECL [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] CL_Model_genRecRun_at)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> mp_tac (Q.SPECL [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] CL_Model_genRecTy_run)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def])
  >> qabbrev_tac `cvGs = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))`
  >> qabbrev_tac `rd = FST (SND R)`
  >> qabbrev_tac `Ms = FST (SND (SND (SND (SND (SND (SND (SND R)))))))`
  >> qabbrev_tac `ctors = FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))`
  >> qabbrev_tac `pre = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))`
  >> qabbrev_tac `feR = CL_classFeR p Ms cvGs rd.recCls (CL_mkFEnv envC)`
  >> qabbrev_tac `cvRus = CL_Model_genCvRus cvGs rd.recCls Ms (CL_structElimLevel p.elim p.large)`
  >> `CL_FEnv_ok feR` by
       simp [Abbr `feR`, CL_classFeR_def, CL_consBlockRecsBareF_mkFEnv, CL_FEnv_ok_mkFEnv]
  >> `LENGTH cvGs = LENGTH p.recs` by metis_tac [CL_classRecTysOk_run]
  >> `LENGTH p.recs <= LENGTH rd.recCls` by
       (Cases_on `LENGTH p.recs = 0` >> simp []
        >> `LENGTH p.recs - 1 < LENGTH p.recs` by decide_tac
        >> `?rc. oEL (LENGTH p.recs - 1) p.recs = SOME rc` by simp [oEL_THM]
        >> res_tac
        >> imp_res_tac (iffLR oEL_EQ_EL) >> decide_tac)
  >> `LENGTH out = LENGTH p.recs` by
       (`LENGTH out = MIN (LENGTH cvGs) (LENGTH rd.recCls)` by metis_tac [CL_classRecsRulesOk_run]
        >> fs [MIN_DEF])
  >> `LENGTH cvRus = LENGTH p.recs` by simp [Abbr `cvRus`, CL_Model_genCvRus_def, MIN_DEF]
  >> `LENGTH (CL_tgtRs out) = LENGTH p.recs` by simp [CL_tgtRs_def]
  >> `!i. i < LENGTH p.recs ==> ?rc c cvG rhss.
       oEL i p.recs = SOME rc /\ oEL i rd.recCls = SOME c /\ oEL i cvGs = SOME cvG /\
       oEL i (CL_tgtRs out) = SOME (cvG, rhss, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx,
                                   (CL_List_getD Ms c CL_instInhabitedTargetMajor).ctors) /\
       oEL i cvRus = SOME (cvG, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx, CL_structElimLevel p.elim p.large) /\
       (?(gty:CL_Expr). CL_ClassRecTyRun CL_CheckMode_verified FF (CL_mkFEnv envC)
         (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R)
         (CL_BlockShape_k p) rc c cvG gty) /\
       CL_classRulesOk_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv envC) feR
         (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R)
         (CL_classRecOf rd.recCls cvGs) cvG c (CL_List_getD ctors c []) = CL_Except_ok rhss` by
       (rpt strip_tac >> `?rc. oEL i p.recs = SOME rc` by simp [oEL_THM]
        >> qpat_assum `!i rc. oEL i p.recs = SOME rc ==> _` (drule_then strip_assume_tac)
        >> qexistsl_tac [`rc`,`c`,`cvG`,`rhss`] >> simp [CL_tgtRs_def, rs_oEL_map]
        >> TRY (qexists_tac `gty` >> first_assum ACCEPT_TAC) >> NO_TAC)
  >> `!i cv. oEL i (MAP FST cvRus) = SOME cv ==>
       CL_BlockShape_rulePrefixAt p i = LENGTH pre /\
       ?ys b. cv.type = CL_closeTelescope (pre ++ ys) 0 b` by
       (rpt strip_tac
        >> `i < LENGTH p.recs` by fs [oEL_EQ_EL]
        >> qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
        >> fs [rs_oEL_map]
        >> metis_tac [CL_recShape_at])
  >> qabbrev_tac `toPair = \(r:CL_ConstantVal # CL_Expr list # num # (CL_ConstantVal # num) list).
         (FST r, FST (SND (SND r)))`
  >> `MAP toPair (CL_tgtRs out) = MAP (\q. (FST q, FST (SND q))) cvRus` by
       (irule rs_oEL_ext >> gen_tac >> Cases_on `i < LENGTH p.recs`
        >- (qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
            >> simp [rs_oEL_map, Abbr `toPair`])
        >> simp [oEL_THM])
  >> `MAP (\(x:CL_ConstantVal # num). let (cv,c) = x in (cv,(CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx))
            (ZIP (cvGs,rd.recCls)) = MAP toPair (CL_tgtRs out)` by
       (irule rs_oEL_ext >> gen_tac
        >> Cases_on `i < LENGTH p.recs`
        >- (qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
            >> `oEL i (ZIP (cvGs,rd.recCls)) = SOME (cvG,c)` by
                 (irule rs_oEL_zip >> simp [])
            >> simp [rs_oEL_map, Abbr `toPair`])
        >> simp [oEL_THM, MIN_DEF])
  >> `feR = CL_mkFEnv (CL_consBlockRecsBare p 0 (MAP toPair (CL_tgtRs out)) envC)` by
       simp [Abbr `feR`, CL_classFeR_def, CL_consBlockRecsBareF_mkFEnv]
  >> `!u. MEM u (MAP (\q. SND (SND q)) cvRus) ==> u = CL_structElimLevel p.elim p.large` by
       (rw [Abbr `cvRus`, CL_Model_genCvRus_def, MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> simp [])
  >> PURE_REWRITE_TAC [CL_RecStageG_def] >> qexists_tac `cvRus`
  >> simp [CL_RecStage_def, CL_RecFamFacts_def]
  >> rpt conj_tac
  >- metis_tac [CL_targetRecPins_inv]
  >- (Cases_on `p.large` >> simp [] >> metis_tac [CL_Level_isEquiv_of_beq, CL_structElimLevel_def])
  >- metis_tac [CL_Level_isEquiv_of_beq]
  >- metis_tac [rs_prefix]
  >- (rpt strip_tac >> qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
      >> qpat_assum `!i c rc cvG. oEL i p.recs = SOME rc ==> _`
           (mp_tac o Q.SPECL [`i`,`c`,`rc`,`cvG`]) >> simp []
      >> disch_then (qspec_then `gty` mp_tac) >> simp [] >> strip_tac
      >> qexists_tac `(fvs,concl,maj,sty,cv0)` >> simp [])
  >- (rpt strip_tac
      >> `i < LENGTH p.recs` by fs [oEL_EQ_EL]
      >> qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
      >> gvs []
      >> `LENGTH rhss = LENGTH (CL_List_getD ctors c [])` by metis_tac [CL_classRulesOk_run]
      >> `LENGTH ctors = LENGTH Ms /\ !j M. oEL j Ms = SOME M ==>
            ?cs. oEL j ctors = SOME cs /\ LENGTH cs = LENGTH M.ctors` by
           (drule CL_classesCtors_run >> simp [] >> metis_tac [CL_classCtorsOf_run])
      >> Cases_on `c < LENGTH Ms`
      >- (`?M. oEL c Ms = SOME M` by simp [oEL_THM]
          >> qpat_assum `!j M. oEL j Ms = SOME M ==> _` (drule_then strip_assume_tac)
          >> simp [CL_List_getD_def, CL_Option_getD_def])
      >> gvs [CL_List_getD_def, CL_Option_getD_def, oEL_THM, CL_instInhabitedTargetMajor_def])
  >- (rpt strip_tac
      >> `c < LENGTH p.recs` by fs [oEL_EQ_EL]
      >> qpat_x_assum `!i. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac)
      >> gvs []
      >> `cvG.levelParams = rc.cvR.levelParams` by
           (qpat_assum `!i n r cv. oEL i p.recs = SOME r ==> _`
              (mp_tac o Q.SPECL [`c`,`c'`,`rc`,`cvG`]) >> simp []
            >> disch_then (qspec_then `gty` mp_tac) >> simp [] >> strip_tac
            >> fs [CL_RecTyGen_def, CL_ConstChecked_def])
      >> `CL_RuleOutOk CL_CheckMode_verified FF
            (CL_consBlockRecsBare p 0 (MAP toPair (CL_tgtRs out)) envC) cvG rhs` by
           (irule rs_rule_out
            >> qpat_assum `CL_classRulesOk_CheckM _ _ _ _ _ _ _ _ = _`
                 (mp_tac o PURE_REWRITE_RULE [ASSUME ``feR = CL_mkFEnv (CL_consBlockRecsBare p 0 (MAP toPair (CL_tgtRs out)) envC)``])
            >> metis_tac [])
      >> qpat_assum `MAP toPair (CL_tgtRs out) = _`
           (fn eq => qpat_x_assum `CL_RuleOutOk _ _ _ _ _`
              (assume_tac o PURE_REWRITE_RULE [eq]))
      >> fs [CL_RuleOutOk_def] >> metis_tac [])
  >> metis_tac [ADD_COMM]
QED
