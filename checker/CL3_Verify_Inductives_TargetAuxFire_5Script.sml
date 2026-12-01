Theory CL3_Verify_Inductives_TargetAuxFire_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Verify_Shift CL_Verify_Subst_1
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CL_Kernel_ExprOps_1 CL_Verify_Shift_1 CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Denote_OpenVars_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_TypeChecker_1
  CL3_Verify_Denote_TeleOpen_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2 CL3_Verify_Inductives_TargetAuxFire_3
  CL3_Verify_Inductives_TargetAuxFire_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nested_index_args[local]:
  !ifs r.
    (!i. i < LENGTH ifs ==> ?ty. oEL i ifs = SOME (CL_Expr_fvar (r+i) ty)) ==>
    MAP (\x. CL_Expr_abstractRange x 0 (r + LENGTH ifs) 0) ifs =
    MAP (\i. CL_Expr_bvar (LENGTH ifs - 1 - i)) (COUNT_LIST (LENGTH ifs))
Proof
  rw [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST] >>
  rename1 ‘i < LENGTH ifs’ >> first_x_assum drule >> simp [oEL_EQ_EL] >> strip_tac >>
  ‘i + r < r + LENGTH ifs’ by (qpat_x_assum ‘i < _’ mp_tac >> numLib.ARITH_TAC) >>
  qpat_x_assum ‘CL_Expr_fvar _ _ = EL _ _’ (assume_tac o GSYM) >>
  simp [CL_Expr_abstractRange_def] >>
  TRY IF_CASES_TAC >> fs [] >> TRY AP_TERM_TAC >> intLib.ARITH_TAC
QED

Theorem nested_guard[local]:
  !P n ty pre hd args b.
    (!t b. P (CL_Expr_forallE t b) ==> P t /\ P b) ==>
    (!f a. P (CL_Expr_app f a) ==> P f /\ P a) ==>
    CL_Expr_stripPis n ty = SOME (pre, CL_Expr_forallE (CL_Expr_mkAppN hd args) b) ==>
    P ty ==> P hd /\ (!x. MEM x args ==> P x)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> disch_tac >> disch_tac >>
  ‘P (CL_Expr_forallE (CL_Expr_mkAppN hd args) b)’ by
    (irule CL_stripPis_pred >> metis_tac []) >>
  ‘P (CL_Expr_mkAppN hd args)’ by metis_tac [] >>
  match_mp_tac (Q.SPECL [‘args’,‘hd’] (MP (Q.SPEC ‘P’ CL_mkAppN_pred) (ASSUME “!f a. P (CL_Expr_app f a) ==> P f /\ P a”))) >> simp []
QED

Theorem nested_telescope[local]:
  !env lps D ls ds ifs bs bod cnP r.
    LENGTH bs = r + LENGTH ifs ==>
    LENGTH ds = cnP ==>
    (!x. MEM x ds ==> CL_Expr_fvarsBelow r x /\ CL_Expr_looseBVarsBounded 0 x) ==>
    (!i. i < LENGTH ifs ==> ?ty. oEL i ifs = SOME (CL_Expr_fvar (r+i) ty)) ==>
    let ty = CL_closeTelescope (bs ++ [CL_Expr_mkAppN (CL_Expr_const D ls) (ds ++ ifs)]) 0 bod in
    CL_Expr_allLevelParamsDefined lps ty ==> CL_Expr_constsResolve env ty ==>
    CL_NestedRead (CL_Expr_constsResolve env) lps ty (r+LENGTH ifs) r cnP ls
      (MAP (CL_Expr_abstractPrefix r 0) ds)
Proof
  rpt gen_tac >> simp [LET_THM] >> rpt disch_tac >>
  qabbrev_tac ‘n = r + LENGTH ifs’ >>
  qabbrev_tac ‘arg = \x. CL_Expr_abstractRange x 0 n 0’ >>
  qabbrev_tac ‘hd = CL_Expr_const D ls’ >>
  qabbrev_tac ‘maj = CL_Expr_mkAppN hd (ds ++ ifs)’ >>
  qabbrev_tac ‘ty = CL_closeTelescope (bs ++ [maj]) 0 bod’ >>
  ‘DROP n (bs ++ [maj]) = [maj]’ by
    (mp_tac (ISPECL [``bs:CL_Expr list``,``[maj:CL_Expr]``] DROP_LENGTH_APPEND) >> simp []) >>
  ‘n <= LENGTH (bs ++ [maj])’ by simp [] >>
  mp_tac (Q.SPECL [‘n’,‘bs ++ [maj]’,‘0’,‘bod’] CL_closeTelescope_stripPis) >>
  (impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac) >>
  ‘CL_Expr_abstractRange maj 0 n 0 = CL_Expr_mkAppN hd (MAP arg (ds ++ ifs))’ by
    simp [Abbr ‘maj’, Abbr ‘hd’, Abbr ‘arg’, CL_abstractRange_mkAppN, CL_Expr_abstractRange_def] >>
  qabbrev_tac ‘body' = CL_Expr_abstractRange (CL_Expr_abstract1 bod n 0) 0 n 1’ >>
  ‘CL_Expr_stripPis n ty = SOME (pre,CL_Expr_forallE (CL_Expr_mkAppN hd (MAP arg (ds ++ ifs))) body')’ by
    (simp [Abbr ‘ty’, Abbr ‘body'’] >>
     qpat_x_assum ‘CL_Expr_stripPis _ _ = _’ mp_tac >>
     simp [CL_closeTelescope_def, CL_Expr_abstractRange_def, Abbr ‘arg’,
           Abbr ‘maj’, Abbr ‘hd’, CL_abstractRange_mkAppN]) >>
  ‘CL_Expr_allLevelParamsDefined lps hd /\
    (!x. MEM x (MAP arg (ds ++ ifs)) ==> CL_Expr_allLevelParamsDefined lps x)’ by
    (mp_tac (Q.SPECL [‘CL_Expr_allLevelParamsDefined lps’,‘n’,‘ty’,‘pre’,‘hd’,‘MAP arg ((ds:CL_Expr list) ++ ifs)’,‘body'’] nested_guard) >>
     fs [CL_Expr_allLevelParamsDefined_def] >> metis_tac []) >>
  ‘CL_Expr_constsResolve env hd /\
    (!x. MEM x (MAP arg (ds ++ ifs)) ==> CL_Expr_constsResolve env x)’ by
    (mp_tac (Q.SPECL [‘CL_Expr_constsResolve env’,‘n’,‘ty’,‘pre’,‘hd’,‘MAP arg ((ds:CL_Expr list) ++ ifs)’,‘body'’] nested_guard) >>
     fs [CL_Expr_constsResolve_def] >> metis_tac []) >>
  ‘!x. MEM x ds ==> arg x = CL_Expr_liftLooseBVars (LENGTH ifs) 0 (CL_Expr_abstractPrefix r 0 x)’ by
    (rw [Abbr ‘arg’, Abbr ‘n’, CL_abstractPrefix_eq] >> irule CL_abstractRange_split >> metis_tac []) >>
  ‘!x. MEM x ds ==> MEM (arg x) (MAP arg (ds ++ ifs))’ by
    (rw [MEM_MAP, MEM_APPEND] >> qexists_tac ‘x’ >> simp []) >>
  ‘MAP arg ds = MAP (CL_Expr_liftLooseBVars (LENGTH ifs) 0) (MAP (CL_Expr_abstractPrefix r 0) ds)’ by
    (simp [MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp []) >>
  ‘MAP arg ifs = MAP (\i. CL_Expr_bvar (LENGTH ifs - 1 - i)) (COUNT_LIST (LENGTH ifs))’ by
    (mp_tac (Q.SPECL [‘ifs’,‘r’] nested_index_args) >>
     fs [Abbr ‘arg’, Abbr ‘n’]) >>
  ‘r <= n /\ n - r = LENGTH ifs’ by simp [Abbr ‘n’] >>
  ‘!x. MEM x ds ==>
     ~CL_Expr_hasFvar (CL_Expr_abstractPrefix r 0 x) /\
     CL_Expr_allLevelParamsDefined lps (CL_Expr_abstractPrefix r 0 x) /\
     CL_Expr_constsResolve env (CL_Expr_abstractPrefix r 0 x) /\
     CL_Expr_looseBVarsBounded r (CL_Expr_abstractPrefix r 0 x)’ by
    (gen_tac >> disch_tac >>
     ‘CL_Expr_allLevelParamsDefined lps (arg x) /\ CL_Expr_constsResolve env (arg x)’ by metis_tac [] >>
     ‘arg x = CL_Expr_liftLooseBVars (LENGTH ifs) 0 (CL_Expr_abstractPrefix r 0 x)’ by metis_tac [] >>
     ‘CL_Expr_fvarsBelow r x /\ CL_Expr_looseBVarsBounded 0 x’ by metis_tac [] >>
     simp [] >> rpt conj_tac
     >- simp [CL_abstractPrefix_eq, CL_abstractRange_hasFvar]
     >- metis_tac [CL_allLevelParamsDefined_liftLooseBVars]
     >- metis_tac [CL_constsResolve_liftLooseBVars]
     >- (mp_tac (Q.SPECL [‘r’,‘x’,‘0’] CL_abstractRange_bounded) >> simp [CL_abstractPrefix_eq])) >>
  simp [CL_NestedRead_def, MEM_MAP] >>
  conj_tac >- fs [Abbr ‘hd’, CL_Expr_allLevelParamsDefined_def, EVERY_MEM] >>
  conj_tac >- metis_tac [] >>
  qexists_tac ‘D’ >>
  simp [CL_Expr_getAppFn_mkAppN, CL_Expr_getAppArgs_mkAppN, Abbr ‘hd’,
        CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, MAP_APPEND]
QED

Theorem nested_generated_ty[local]:
  !g c M ty.
    CL_List_getD g.cls c CL_instInhabitedTargetMajor = M ==>
    CL_classGenRecTy g c = SOME ty ==>
    ?ifs bod.
      LENGTH ifs = M.nIdx /\
      (!i. i < LENGTH ifs ==> ?t. oEL i ifs = SOME (CL_Expr_fvar (LENGTH g.pre+i) t)) /\
      ty = CL_closeTelescope
        ((g.pre ++ MAP (CL_ClassGen_binder g) ifs) ++
         [CL_Expr_mkAppN (CL_Expr_const M.ind M.lvls) (M.ds ++ ifs)]) 0 bod
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_classGenRecTy_def, CL_ClassGen_major_def] >>
  Cases_on ‘CL_instPisWith M.ds (CL_List_getD g.formerTys c CL_instInhabitedExpr)’ >> simp [] >>
  Cases_on ‘CL_openPisAtFvars M.nIdx x (LENGTH g.pre)’ >> simp [] >>
  PairCases_on ‘x'’ >> simp [] >> disch_tac >>
  drule_then strip_assume_tac CL_Verify_openPisAtFvars_stripPis >>
  qexistsl_tac [‘x'0’,
     ‘CL_Expr_mkAppN (CL_ClassGen_motVar g c)
       (x'0 ++ [CL_Expr_fvar (LENGTH x'0 + LENGTH g.pre)
         (CL_Expr_mkAppN (CL_Expr_const M.ind M.lvls) (M.ds ++ x'0))])’] >>
  simp [] >> metis_tac [ADD_COMM]
QED

Theorem nested_class_scope[local]:
  !mode env p formerTys tbl FF Ms0 Ms c.
    CL_classesNfs_CheckM (CL_fueledOps mode FF) env p formerTys tbl Ms0 = CL_Except_ok Ms ==>
    (!M. MEM M Ms0 ==> CL_ClassOutParams p.nP M) ==>
    CL_ClassOutParams p.nP (CL_List_getD Ms c CL_instInhabitedTargetMajor)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  drule_then strip_assume_tac CL_classesNfs_run >>
  Cases_on ‘oEL c Ms’
  >- simp [CL_List_getD_def, CL_Option_getD_def, CL_ClassOutParams_def, CL_instInhabitedTargetMajor_def] >>
  ‘c < LENGTH Ms0’ by fs [oEL_EQ_EL] >>
  ‘oEL c Ms0 = SOME (EL c Ms0)’ by simp [oEL_EQ_EL] >>
  ‘CL_ClassOutParams p.nP (EL c Ms0)’ by metis_tac [EL_MEM] >>
  qpat_x_assum ‘!i M0. oEL i Ms0 = SOME M0 ==> _’ (drule_then strip_assume_tac) >>
  gvs [CL_List_getD_def, CL_Option_getD_def, CL_ClassOutParams_def]
QED

Theorem nested_rec_fenv_ok[local]:
  !p xs i fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p i xs fe)
Proof
  gen_tac >> Induct >> simp [CL_consBlockRecsBareF_def] >>
  Cases >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

(* Lean: ConLeche.genStage_nestedRead  Verify_Inductives_TargetAuxFire.lean:508 *)
Theorem CL_genStage_nestedRead:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num) (SS:CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenStageRun mode FF (CL_mkFEnv env) p nestedBit params tbl rd Ms0 block out (FST SS) (FST (SND SS))
      (FST (SND (SND SS)))
      (FST (SND (SND (SND SS))))
      (FST (SND (SND (SND (SND SS)))))
      (SND (SND (SND (SND (SND SS))))) ==>
    LENGTH params = p.nP ==>
    (!(M:CL_TargetMajor). MEM M Ms0 ==> CL_ClassOutParams p.nP M) ==>
    (!(j:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL j out = SOME t ==>
       (FST (SND t)).member = NONE ==>
       CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST t).levelParams (FST t).type
         (CL_BlockShape_majorIdxAt p j)
         (CL_BlockShape_rulePrefixAt p j)
         (FST (SND t)).nPc
         (FST (SND t)).lvls
         (MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt p j) 0) (FST (SND t)).ds))
Proof
  rpt gen_tac >> PairCases_on ‘SS’ >>
  simp [CL_GenStageRun_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  disch_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  qabbrev_tac ‘g = CL_genRecGen p params SS1 SS3 rd SS2 SS4’ >>
  ‘CL_FEnv_ok (CL_mkFEnv env)’ by simp [CL_FEnv_ok_mkFEnv] >>
  ‘CL_FEnv_ok (CL_classFeR p SS1 SS5 rd.recCls (CL_mkFEnv env))’ by
    simp [CL_classFeR_def, nested_rec_fenv_ok] >>
  mp_tac (Q.SPECL [‘mode’,‘CL_mkFEnv env’] CL_classRecTysOk_run) >> simp [] >>
  disch_then (qspecl_then [‘g’,‘CL_BlockShape_k p’,‘FF’,‘p.recs’,‘SS0’,‘rd.recCls’,‘SS5’] mp_tac) >>
  simp [] >> strip_tac >>
  mp_tac (Q.SPECL [‘mode’,‘CL_mkFEnv env’] CL_classRecsRulesOk_run) >> simp [] >>
  disch_then (qspec_then ‘CL_classFeR p SS1 SS5 rd.recCls (CL_mkFEnv env)’ mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘g’,‘CL_classRecOf rd.recCls SS5’,‘FF’,‘SS5’,‘rd.recCls’,‘out’] mp_tac) >>
  simp [] >> strip_tac >>
  ‘j < LENGTH out’ by fs [oEL_EQ_EL] >>
  ‘j < LENGTH p.recs’ by (fs [MIN_DEF] >> numLib.ARITH_TAC) >>
  qabbrev_tac ‘rc = EL j p.recs’ >>
  ‘oEL j p.recs = SOME rc’ by simp [oEL_EQ_EL, Abbr ‘rc’] >>
  ‘CL_BlockShape_majorIdxAt p j = rc.mI /\ CL_BlockShape_rulePrefixAt p j = rc.rP’ by
    simp [CL_BlockShape_majorIdxAt_def, CL_BlockShape_rulePrefixAt_def, CL_List_getD_def, CL_Option_getD_def] >>
  qpat_x_assum ‘!i rc. oEL i p.recs = _ ==> _’ (drule_then strip_assume_tac) >>
  qpat_x_assum ‘!i cvG c. oEL i SS5 = _ ==> _’ (drule_all_then strip_assume_tac) >>
  qabbrev_tac ‘M = CL_List_getD g.cls c CL_instInhabitedTargetMajor’ >>
  ‘t = (cvG,M,rhss)’ by metis_tac [optionTheory.SOME_11] >>
  gvs [CL_ClassRecTyRun_def] >>
  drule_then strip_assume_tac CL_classConstOk_inv >>
  ‘CL_List_getD g.cls c CL_instInhabitedTargetMajor = M’ by simp [Abbr ‘M’] >>
  drule_all_then strip_assume_tac nested_generated_ty >>
  ‘LENGTH g.pre = LENGTH params + LENGTH rd.slots /\ g.nP = p.nP /\ g.slots = rd.slots /\ g.cls = SS1’ by
    (simp [Abbr ‘g’, CL_genRecGen_def] >>
     drule CL_ClassGen_prefixBinders_length >> simp [CL_genRecGen_def]) >>
  ‘CL_ClassOutParams p.nP (CL_List_getD SS1 c CL_instInhabitedTargetMajor)’ by
    (qspecl_then [‘mode’,‘env’,‘p’,‘MAP (\x:CL_ConstantVal. x.type) (CL_BlockShape_formers p)’,
                   ‘tbl’,‘FF’,‘Ms0’,‘SS1’,‘c’] mp_tac nested_class_scope >>
     fs [CL_mkFEnv_def, CL_FEnv_ofParts_def]) >>
  ‘CL_ClassOutParams p.nP M’ by metis_tac [] >>
  qpat_x_assum ‘CL_ClassOutParams p.nP M’ mp_tac >>
  simp [CL_ClassOutParams_def] >> strip_tac >>
  ‘!a. MEM a M.ds ==> CL_Expr_fvarsBelow (LENGTH g.pre) a /\ CL_Expr_looseBVarsBounded 0 a’ by
    (rw [CL_Expr_fvarsBelow_iff, GSYM CL_Expr_fvarB_eq, CL_Expr_looseBVarsBounded_iff, GSYM CL_Expr_bvarB_eq] >>
     qpat_x_assum ‘!x. MEM x M.ds ==> _’ drule >> simp [] >> intLib.ARITH_TAC) >>
  qspecl_then [‘env’,‘rc.cvR.levelParams’,‘M.ind’,‘M.lvls’,‘M.ds’,‘ifs’,
                ‘g.pre ++ MAP (CL_ClassGen_binder g) ifs’,‘bod’,‘M.nPc’,‘LENGTH g.pre’]
    mp_tac nested_telescope >>
  PURE_REWRITE_TAC [LET_THM, LENGTH_APPEND, LENGTH_MAP] >> BETA_TAC >>
  (impl_tac >- REFL_TAC) >>
  (impl_tac >- (first_assum ACCEPT_TAC)) >>
  (impl_tac >- (first_assum ACCEPT_TAC)) >>
  (impl_tac >- (first_assum ACCEPT_TAC)) >>
  (impl_tac >- (qpat_x_assum ‘CL_Expr_allLevelParamsDefined _ _’ mp_tac >> simp [])) >>
  (impl_tac >- (qpat_x_assum ‘CL_Expr_constsResolve _ _’ mp_tac >> simp [])) >>
  disch_tac >>
  ‘LENGTH g.pre = LENGTH rd.slots + p.nP’ by (simp [] >> intLib.ARITH_TAC) >>
  qpat_x_assum ‘CL_NestedRead _ _ _ _ _ _ _ _’ mp_tac >>
  simp [Once (GSYM ADD_ASSOC)] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []
QED
