Theory CL3_Model_Inductives_GenRecPreRun_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Term_Syntax CLT_Kernel_CoreDefs
  CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec
  CL_Verify_Denote_IndFrame_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_GenRecStage_2
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genFrame_getD:
  oEL i xs = SOME x ==> CL_List_getD xs i d = x
Proof
  simp [CL_List_getD_def, CL_Option_getD_def]
QED

Theorem genFrame_oEL_mem:
  oEL i xs = SOME x ==> MEM x xs
Proof
  rw [oEL_EQ_EL] >> metis_tac [MEM_EL]
QED

Theorem genFrame_bare_ok:
  !rs m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m rs fe)
Proof
  Induct >- simp [CL_consBlockRecsBareF_def] >>
  rpt strip_tac >>
  rename1 `CL_FEnv_ok (CL_consBlockRecsBareF p m (hd::rs) fe)` >>
  Cases_on `hd` >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

Theorem genFrame_feR_ok:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvGs rs fe)
Proof
  simp [CL_classFeR_def, genFrame_bare_ok]
QED

Theorem genFrame_rule_open:
  CL_classGenRule g recOf lvls cls x = SOME gen ==>
  ?fvs cb ws. CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre) = SOME (fvs,cb) /\
              CL_targetPiDomsWith fvs x.tyN = SOME ws
Proof
  simp [CL_classGenRule_def] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  pairarg_tac >> fs [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  pairarg_tac >> fs [] >> BasicProvers.TOP_CASE_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.genRun_frame  Model_Inductives_GenRecPreRun.lean:324 *)
Theorem CL_Model_genRun_frame:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    !(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
      CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
      CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
      (!(c:num) (j:num).
         c < LENGTH (CL_tgtRs out) ==>
         j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
         (?(cls:num) (ctor:CL_ConstantVal # num) (fvs:CL_Expr list) (cb:CL_Expr).
            CL_Model_genClsOf (FST (SND R)) c = cls /\
            CL_Model_tgtMajor out c = CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) cls CL_instInhabitedTargetMajor /\
            oEL j (CL_Model_tgtMajor out c).ctors = SOME ctor /\
            CL_Model_tgtCtorOf out c j = ctor /\
            (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
               CL_ClassCtorRun CL_CheckMode_verified FF envC p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p)) (FST (SND R)) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) cls ctor (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j) (FST x1) (FST (SND x1)) (FST (SND (SND x1))) (FST (SND (SND (SND x1)))) (FST (SND (SND (SND (SND x1))))) (SND (SND (SND (SND (SND x1))))) /\ T) /\
            (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j).nF = SND ctor /\
            CL_Model_tgtCrest out c j = (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j).tyD /\
            CL_Model_tgtRP p c = LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) /\
            CL_openPisAtFvars (SND ctor) (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j).tyD (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))) = SOME (fvs, cb) /\
            CL_Model_tgtFieldFvs p out c j = fvs /\
            CL_Model_tgtCbody p out c j = cb /\
            (?ws. CL_targetPiDomsWith fvs (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j).tyN = SOME ws) /\
            MEM (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j) (CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R).ctors cls [])))
Proof
  rpt strip_tac >>
  qspecl_then [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] mp_tac
    CL_Model_genRecTy_shape >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] mp_tac
    CL_Model_genRun_at >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `c` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qpat_x_assum `!cc rr vv tt. CL_ClassRecTyRun _ _ _ _ _ _ _ _ _ ==> _`
    (fn th => drule th >> strip_tac) >>
  PairCases_on `R` >> fs [CL_GenRecRun_g_def] >>
  qspecl_then [`out`,`c`] mp_tac CL_Model_genRun_nCt >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `j < LENGTH (CL_Model_tgtMajor out c).ctors` by metis_tac [] >>
  `?ctor. oEL j (CL_Model_tgtMajor out c).ctors = SOME ctor` by simp [oEL_THM] >>
  `oEL cls R7 = SOME (CL_List_getD R7 cls CL_instInhabitedTargetMajor)` by
    (Cases_on `cls < LENGTH R7` >> simp [oEL_THM, CL_List_getD_def, CL_Option_getD_def] >>
     fs [CL_List_getD_def, oEL_THM, CL_Option_getD_def, CL_instInhabitedTargetMajor_def]) >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  ` (CL_mkFEnv envC).env = envC` by simp [CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  qpat_x_assum `CL_classesCtors_CheckM _ _ _ _ _ _ _ _ = _`
    (mp_tac o MATCH_MP CL_classesCtors_run) >>
  simp [] >> strip_tac >>
  pop_assum (qspecl_then [`cls`,`CL_List_getD R7 cls CL_instInhabitedTargetMajor`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> simp [] >> strip_tac >>
  qpat_x_assum `CL_classCtorsOf_CheckM _ _ _ _ _ _ _ _ = _`
    (mp_tac o MATCH_MP CL_classCtorsOf_run) >>
  strip_tac >> pop_assum (qspecl_then [`j`,`ctor`] mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  `CL_List_getD R8 cls [] = xs` by metis_tac [genFrame_getD] >>
  `CL_Model_genCtorAt (CL_genRecGen p (R2:CL_NestCtx).params R7 R9 R1 R8 R10) R1 c j = x` by
    (simp [CL_Model_genCtorAt_def, CL_genRecGen_def] >> metis_tac [genFrame_getD]) >>
  `CL_FEnv_ok (CL_mkFEnv envC) /\
   CL_FEnv_ok (CL_classFeR p R7 R11 R1.recCls (CL_mkFEnv envC))` by
    simp [CL_FEnv_ok_mkFEnv, genFrame_feR_ok] >>
  qspecl_then [`CL_CheckMode_verified`,`CL_mkFEnv envC`] mp_tac CL_classRecsRulesOk_run >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_classFeR p R7 R11 R1.recCls (CL_mkFEnv envC)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`CL_genRecGen p (R2:CL_NestCtx).params R7 R9 R1 R8 R10`,
    `CL_classRecOf R1.recCls R11`,`FF`,`R11`,`R1.recCls`,`out`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  pop_assum (qspecl_then [`c`,`cvG`,`cls`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
  qspecl_then [`CL_CheckMode_verified`,`CL_mkFEnv envC`] mp_tac CL_classRulesOk_run >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_classFeR p R7 R11 R1.recCls (CL_mkFEnv envC)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`CL_genRecGen p (R2:CL_NestCtx).params R7 R9 R1 R8 R10`,
    `CL_classRecOf R1.recCls R11`,`cvG`,`cls`,`FF`,`xs`,`rhss'`] mp_tac) >>
  impl_tac >- (qpat_x_assum `CL_classRulesOk_CheckM _ _ _ _ _ _ _ _ = _` mp_tac >>
               simp [CL_genRecGen_def]) >> strip_tac >>
  pop_assum (qspecl_then [`j`,`x`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  drule genFrame_rule_open >> simp [CL_genRecGen_def] >> strip_tac >>
  `CL_Model_tgtRP p c = LENGTH R10` by (simp [CL_Model_tgtRP_def] >> metis_tac [genFrame_getD]) >>
  `CL_Model_tgtCtorOf out c j = ctor` by (simp [CL_Model_tgtCtorOf_def] >> metis_tac [genFrame_getD]) >>
  `x.nF = SND ctor /\ CL_Model_tgtCrest out c j = x.tyD` by
    (qpat_x_assum `CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_ClassCtorRun_def]) >> conj_tac
     >- (qpat_x_assum `x = <| cv := _; nF := _; kinds := _; tyD := _; tyN := _ |>`
           (mp_tac o AP_TERM ``CL_ClassCtor_nF``) >> simp []) >>
     simp [CL_Model_tgtCrest_def, CL_Option_getD_def]) >>
  `CL_openPisAtFvars (SND ctor) x.tyD (LENGTH R10) = SOME (fvs, cb)` by metis_tac [] >>
  `MEM x xs` by metis_tac [genFrame_oEL_mem] >>
  simp [CL_Model_tgtFieldFvs_def, CL_Model_tgtCbody_def, CL_Option_getD_def] >>
  conj_tac >- metis_tac [] >>
  qexists_tac `x1'` >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.genRun_nF  Model_Inductives_GenRecPreRun.lean:395 *)
Theorem CL_Model_genRun_nF:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    !(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
      CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
      CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
      (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (c:num).
         c < LENGTH (CL_tgtRs out) ==>
         (!(j:num).
            j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
            (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND R)) c j).nF = LENGTH (CL_Model_tgtFdomsAV p out acval envC psi c j)))
Proof
  rpt strip_tac >>
  qspecl_then [`FF`,`env1`,`envC`,`p`,`nb`,`pos`,`block`,`out`,`R`] mp_tac
    CL_Model_genRun_frame >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`,`j`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  drule CL_Verify_openPisAtFvars_length >>
  simp [CL_Model_tgtFdomsAV_def, CL_Model_readOpenedDoms_length_eq]
QED
