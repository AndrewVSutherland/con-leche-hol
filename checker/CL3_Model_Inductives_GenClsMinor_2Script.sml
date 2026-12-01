Theory CL3_Model_Inductives_GenClsMinor_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL3_Verify_CheckerF_1 CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs CL_Verify_Shift_1
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_ExprOps CL_Kernel_Name_1 CLT_Verify_Shift CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2
  CL3_Verify_Inductives_GenDepth_3 CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_GenRuleFree_1 CL3_Model_Inductives_GenRuleFree_2 CL3_Model_Inductives_GenRuleFree_3
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_10
  CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_16
  CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18 CL3_Model_Inductives_GenRecRules_19
  CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_22
  CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_GenRecRules_24 CL3_Model_Inductives_GenRecRules_25
  CL3_Model_Inductives_GenRecRules_26 CL3_Model_Inductives_GenRecRules_27 CL3_Model_Inductives_GenRecRules_28
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_GenClsMinor_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem gen_minor_find_some[local]:
  !l P x. FIND P l = SOME x ==> P x /\ MEM x l
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

Theorem gen_minor_mem_oel[local]:
  MEM x l <=> ?i. oEL i l = SOME x
Proof
  simp [oEL_THM, MEM_EL] >> metis_tac []
QED

Theorem gen_minor_slot_some[local]:
  CL_Model_genSlotOf gg cls nm = SOME s /\ s < LENGTH gg.slots ==>
  ?ihs. oEL s gg.slots = SOME (CL_ClassSlot_minor cls nm ihs)
Proof
  strip_tac >>
  fs [CL_Model_genSlotOf_def] >>
  drule gen_minor_find_some >>
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
  Cases_on ‘EL s gg.slots’ >> simp []
QED

Theorem gen_minor_ctor_run_cv[local]:
  CL_ClassCtorRun mode FF env p tys rd Ms cls ctor x Es e s ihs fvs oo ==>
  x.cv = FST ctor
Proof
  simp [CL_ClassCtorRun_def] >> strip_tac >>
  pop_assum (fn th => mp_tac (AP_TERM (Term ‘CL_ClassCtor_cv’) th)) >> simp []
QED

Theorem gen_minor_scoped_fvars[local]:
  CL_ScB d e /\ d <= k ==> CL_Expr_fvarsBelow k e
Proof
  simp [CL_ScB_def] >> metis_tac [CL_Expr_WScoped_fvarsBelow, CL_Expr_fvarsBelow_mono]
QED

Theorem gen_minor_rec_kind[local]:
  MEM (i,(t,tele)) (CL_ClassCtor_recs x) ==>
  MEM (CL_ClassField_recursive t tele) x.kinds
Proof
  simp [CL_ClassCtor_recs_def] >> metis_tac [CL_ClassGen_recs_mem, CL_ClassField_mem_of_getD]
QED

Theorem gen_minor_motive_before[local]:
  CL_ClassGenScoped gg /\
  oEL s gg.slots = SOME (CL_ClassSlot_minor cls x.cv.name ihs) /\
  MEM x (CL_List_getD gg.ctors cls []) /\
  (t = cls \/ (?i tele. MEM (i,(t,tele)) (CL_ClassCtor_recs x))) ==>
  ?st. CL_ClassRead_motiveSlot (<|slots := gg.slots; recCls := []|> : CL_ClassRead) t = SOME st /\ st < s
Proof
  simp [CL_ClassGenScoped_def] >> strip_tac >> gvs [] >>
  metis_tac [gen_minor_rec_kind]
QED

Theorem gen_minor_at_pre[local]:
  CL_ClassGenScoped gg /\
  oEL s gg.slots = SOME (CL_ClassSlot_minor cls x.cv.name ihs) /\
  MEM x (CL_List_getD gg.ctors cls []) /\
  CL_ScB (gg.nP + s) TT /\ CL_ClassGen_minorTy gg cls x (gg.nP + s) = SOME TT ==>
  CL_ClassGen_minorTy gg cls x (LENGTH gg.pre) = SOME TT
Proof
  strip_tac >>
  ‘CL_ClassGen_prefixBinders gg = SOME gg.pre’ by fs [CL_ClassGenScoped_def] >>
  ‘LENGTH gg.pre = gg.nP + LENGTH gg.slots’ by metis_tac [CL_ClassGen_prefixBinders_scoped] >>
  ‘s < LENGTH gg.slots’ by fs [oEL_THM] >>
  ‘gg.nP + s + (LENGTH gg.pre - (gg.nP + s)) = LENGTH gg.pre’ by decide_tac >>
  qspecl_then [‘gg’, ‘cls’, ‘x’, ‘gg.nP + s’] mp_tac CL_ClassGen_minorTy_depth >>
  impl_tac >- (irule gen_minor_scoped_fvars >> qexists_tac ‘gg.nP’ >> fs [CL_ClassGenScoped_def] >> metis_tac [arithmeticTheory.LESS_EQ_ADD]) >>
  impl_tac >- (irule gen_minor_scoped_fvars >> qexists_tac ‘gg.nP’ >> fs [CL_ClassGenScoped_def] >> metis_tac [arithmeticTheory.LESS_EQ_ADD]) >>
  impl_tac >- (rpt strip_tac >> irule gen_minor_scoped_fvars >> qexists_tac ‘gg.nP’ >> fs [CL_ClassGenScoped_def] >> metis_tac [arithmeticTheory.LESS_EQ_ADD]) >>
  impl_tac >- (
    gen_tac >> disch_tac >>
    ‘?st. CL_ClassRead_motiveSlot (<|slots := gg.slots; recCls := []|> : CL_ClassRead) t = SOME st /\ st < s’
      by metis_tac [gen_minor_motive_before] >>
    fs [CL_Option_getD_def]) >>
  disch_then (qspec_then ‘TT’ mp_tac) >>
  impl_tac >- metis_tac [gen_minor_scoped_fvars, arithmeticTheory.LESS_EQ_REFL] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘LENGTH gg.pre - (gg.nP + s)’ mp_tac) >>
  simp []
QED

Theorem gen_minor_ct_lookup_inj[local]:
  (!i ctor. oEL i ctors = SOME ctor ==>
    ?iT. CL_Env_findQ env (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) np (SND ctor) iT)) /\
  oEL i ctors = SOME ctor /\ oEL j ctors = SOME ctor' /\ (FST ctor).name = (FST ctor').name ==>
  ctor = ctor'
Proof
  rpt strip_tac >>
  ‘?iT. CL_Env_findQ env (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) np (SND ctor) iT)’ by metis_tac [] >>
  ‘?iT. CL_Env_findQ env (FST ctor').name = SOME (CL_ConstantInfo_ctorInfo (FST ctor') np (SND ctor') iT)’ by metis_tac [] >>
  ‘CL_ConstantInfo_ctorInfo (FST ctor) np (SND ctor) iT = CL_ConstantInfo_ctorInfo (FST ctor') np (SND ctor') iT'’ by metis_tac [SOME_11] >>
  PairCases_on ‘ctor’ >> PairCases_on ‘ctor'’ >> fs []
QED

(* Lean: ConLeche.Model.genMinorSetup  Model_Inductives_GenClsMinor.lean:118 *)
Theorem CL_Model_genMinorSetup:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
    CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
    (!(j:num) (r:CL_ConstantVal # CL_Expr list # num # (CL_ConstantVal # num) list).
       oEL j (CL_tgtRs out) = SOME r ==>
       !(i:num) (ctor:CL_ConstantVal # num).
         oEL i (SND (SND (SND r))) = SOME ctor ==>
         ?(iT:CL_Name).
           CL_Env_findQ envC (FST ctor).name =
             SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)) ==>
    !(c:num) (j:num).
      c < LENGTH (CL_tgtRs out) ==>
      j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
      ?(cls:num) (s:num) (x:CL_ClassCtor) (TT:CL_Expr) (res:CL_Expr) (ws:CL_Expr list) (ihs:CL_Expr list).
        CL_Model_genClsOf (FST (SND R)) c = cls /\
        CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j = x /\
        CL_Model_genMinorSlot (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j = s /\
        MEM x (CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).ctors cls []) /\
        CL_Model_tgtMajor out c = (CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).cls cls CL_instInhabitedTargetMajor) /\
        (?(ihs0:(num # num) list). oEL s (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).slots = SOME (CL_ClassSlot_minor cls (CL_ClassCtor_cv x).name ihs0)) /\
        oEL ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + s) (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre = SOME TT /\
        CL_ScB ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + s) TT /\
        CL_BlockShape_rulePrefixAt pp c = LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre /\
        CL_openPisAtFvars x.nF x.tyD (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre) = SOME (CL_Model_tgtFieldFvs pp out c j, res) /\
        CL_Model_tgtCbody pp out c j = res /\
        SND (CL_Model_tgtCtorOf out c j) = x.nF /\
        FST (CL_Model_tgtCtorOf out c j) = CL_ClassCtor_cv x /\
        CL_targetPiDomsWith (CL_Model_tgtFieldFvs pp out c j) x.tyN = SOME ws /\
        LENGTH ihs = LENGTH (CL_ClassCtor_recs x) /\
        (!(l:num) (i:num) (t:num) (tele:num).
           oEL l (CL_ClassCtor_recs x) = SOME (i, (t, tele)) ==>
           (?(ty:CL_Expr).
              CL_ClassGen_ihTy (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) t tele (CL_List_getD ws i CL_instInhabitedExpr)
                (CL_List_getD (CL_Model_tgtFieldFvs pp out c j) i CL_instInhabitedExpr)
                (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre + x.nF + l) = SOME ty /\
              oEL l ihs = SOME ty) /\
           (?(n:CL_Name). CL_classRecOf ((FST (SND R))).recCls (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) t = SOME n) /\
           (?(xs:CL_Expr list) (idx:CL_Expr list).
              CL_ClassGen_ihParts (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) t tele (CL_List_getD ws i CL_instInhabitedExpr) (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre + x.nF) =
                SOME (xs, idx)) /\
           (?(st:num).
              CL_ClassRead_motiveSlot (<| slots := (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).slots ; recCls := [] |> : CL_ClassRead) t = SOME st /\
              st < s)) /\
        (?(sc:num).
           CL_ClassRead_motiveSlot (<| slots := (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).slots ; recCls := [] |> : CL_ClassRead) cls = SOME sc /\
           sc < s) /\
        TT =
          CL_closeTelescope (MAP (CL_ClassGen_binder (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R)) (CL_Model_tgtFieldFvs pp out c j) ++ ihs)
            (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre)
            (CL_Expr_mkAppN (CL_ClassGen_motVar (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) cls)
               (DROP (CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).cls cls CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgs res) ++
                [CL_Expr_mkAppN (CL_Expr_const (CL_ClassCtor_cv x).name (CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).cls cls CL_instInhabitedTargetMajor).lvls) ((CL_List_getD (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).cls cls CL_instInhabitedTargetMajor).ds ++ CL_Model_tgtFieldFvs pp out c j)]))
Proof
  rpt strip_tac >>
  ‘CL_FEnv_ok (CL_mkFEnv env1) /\ CL_FEnv_ok (CL_mkFEnv envC)’
    by simp [CL_FEnv_ok_mkFEnv] >>
  qspecl_then [‘envC’, ‘FF’, ‘pp’, ‘CL_tgtRs out’] mp_tac CL_Model_tgtRule_exists >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘c’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘j’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [‘ctor’, ‘rhs’] strip_assume_tac) >>
  ‘oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))’ by simp [oEL_THM] >>
  qspecl_then [‘CL_CheckMode_verified’, ‘FF’, ‘CL_mkFEnv env1’, ‘env1’, ‘CL_mkFEnv envC’, ‘pp’, ‘nb’, ‘pos’, ‘block’, ‘out’, ‘R’] mp_tac CL_genRuleAt >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘c’, ‘EL c (CL_tgtRs out)’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘j’, ‘ctor’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘rhs’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [‘rc’, ‘cls0’, ‘x’, ‘gen’] strip_assume_tac) >>
  qspecl_then [‘CL_CheckMode_verified’, ‘FF’, ‘CL_mkFEnv env1’] mp_tac CL_Model_genFrameAt >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘env1’, ‘CL_mkFEnv envC’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘pp’, ‘nb’, ‘pos’, ‘block’, ‘out’, ‘R’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘c’, ‘EL c (CL_tgtRs out)’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘j’, ‘ctor’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘rhs’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [‘cls’, ‘xx’, ‘fvsR’, ‘resR’] strip_assume_tac) >>
  qabbrev_tac ‘gg = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R’ >>
  ‘cls0 = cls’ by metis_tac [SOME_11] >>
  qpat_x_assum ‘cls0 = cls’ SUBST_ALL_TAC >>
  ‘CL_Model_genClsOf (FST (SND R)) c = cls’
    by fs [CL_Model_genClsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  ‘CL_Model_genCtorAt gg (FST (SND R)) c j = x’
    by fs [CL_Model_genCtorAt_def, CL_List_getD_def, CL_Option_getD_def] >>
  ‘xx = x’ by metis_tac [] >>
  qpat_x_assum ‘xx = x’ SUBST_ALL_TAC >>
  qpat_x_assum ‘CL_classGenRule _ _ _ _ _ = SOME _’
    (qx_choosel_then [‘s’, ‘fvsG’, ‘resG’, ‘wsG’, ‘ihsG’] strip_assume_tac o
     MATCH_MP CL_Model_classGenRule_spec) >>
  ‘CL_Model_genMinorSlot gg (FST (SND R)) c j = s’
    by gvs [CL_Model_genMinorSlot_def, GSYM CL_Model_genSlotOf_def, CL_Option_getD_def] >>
  ‘?ihs0. oEL s gg.slots = SOME (CL_ClassSlot_minor cls x.cv.name ihs0)’
    by metis_tac [gen_minor_slot_some] >>
  ‘?yy TT. FIND (\y. y.cv.name = x.cv.name) (CL_List_getD gg.ctors cls []) = SOME yy /\
    CL_ClassGen_minorTy gg cls yy (gg.nP + s) = SOME TT /\ oEL (gg.nP + s) gg.pre = SOME TT’
    by metis_tac [CL_ClassGen_prefixBinders_minor] >>
  ‘yy.cv.name = x.cv.name /\ ?ii. oEL ii (CL_List_getD gg.ctors cls []) = SOME yy’
    by (qpat_x_assum ‘FIND _ _ = SOME yy’ (mp_tac o MATCH_MP gen_minor_find_some) >> simp [gen_minor_mem_oel]) >>
  qspecl_then [‘CL_CheckMode_verified’, ‘FF’, ‘CL_mkFEnv env1’] mp_tac CL_Model_genClassCtorAt >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘env1’, ‘envC’, ‘pp’, ‘nb’, ‘pos’, ‘block’, ‘out’, ‘R’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘cls’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘ii’, ‘yy’] mp_tac) >>
  impl_tac >- (metis_tac [markerTheory.Abbrev_def]) >>
  strip_tac >>
  rename1 ‘CL_ClassCtorRun _ _ _ _ _ _ _ _ ctor' yy _ _ _ _ _ _’ >>
  ‘gg.cls = FST (SND (SND (SND (SND (SND (SND (SND R)))))))’
    by (unabbrev_all_tac >> simp [CL_GenRecRun_g_def, CL_genRecGen_def]) >>
  ‘oEL ii (SND (SND (SND (EL c (CL_tgtRs out))))) = SOME ctor'’ by fs [] >>
  ‘yy.cv = FST ctor'’ by metis_tac [gen_minor_ctor_run_cv] >>
  ‘(FST ctor).name = (FST ctor').name’ by fs [] >>
  ‘ctor = ctor'’ by (
    qpat_x_assum ‘!k r. oEL k (CL_tgtRs out) = SOME r ==> _’
      (qspecl_then [‘c’, ‘EL c (CL_tgtRs out)’] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    metis_tac [gen_minor_ct_lookup_inj]) >>
  ‘yy = x’ by (fs [CL_mkFEnv_env] >> metis_tac [CL_Model_classCtorRun_unique]) >>
  qpat_x_assum ‘yy = x’ SUBST_ALL_TAC >>
  ‘CL_ScB (gg.nP + s) TT’ by metis_tac [CL_ClassGen_minorTy_scoped] >>
  ‘CL_ClassGen_minorTy gg cls x (LENGTH gg.pre) = SOME TT’ by metis_tac [gen_minor_at_pre] >>
  qpat_x_assum ‘CL_ClassGen_minorTy gg cls x (LENGTH gg.pre) = SOME TT’
    (qx_choosel_then [‘fvsU’, ‘resU’, ‘wsU’, ‘ihsU’] strip_assume_tac o
     MATCH_MP CL_ClassGen_minorTy_unfold) >>
  ‘CL_openPisAtFvars x.nF x.tyD (LENGTH gg.pre) = SOME (CL_Model_tgtFieldFvs pp out c j,CL_Model_tgtCbody pp out c j)’
    by metis_tac [] >>
  ‘fvsU = CL_Model_tgtFieldFvs pp out c j /\ resU = CL_Model_tgtCbody pp out c j’
    by metis_tac [SOME_11, pairTheory.PAIR_EQ] >>
  ‘fvsG = CL_Model_tgtFieldFvs pp out c j’ by metis_tac [SOME_11, pairTheory.PAIR_EQ] >>
  ‘wsG = wsU’ by metis_tac [SOME_11] >>
  qpat_x_assum ‘fvsU = _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘fvsG = _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘resU = _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘wsG = wsU’ SUBST_ALL_TAC >>
  qexistsl_tac [‘cls’, ‘s’, ‘x’, ‘TT’, ‘CL_Model_tgtCbody pp out c j’, ‘wsU’, ‘ihsU’] >>
  simp [] >>
  conj_tac >- (
    rpt gen_tac >> disch_tac >>
    qpat_x_assum ‘!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _’
      (qspecl_then [‘l’, ‘(i,t,tele)’] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    simp [] >> strip_tac >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    TRY (qexists_tac ‘r’ >> first_assum ACCEPT_TAC) >>
    TRY (qexistsl_tac [‘xs’, ‘idx’] >> metis_tac []) >>
    metis_tac [gen_minor_motive_before, gen_minor_mem_oel]) >>
  metis_tac [gen_minor_motive_before]
QED
