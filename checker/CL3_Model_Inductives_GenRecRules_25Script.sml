Theory CL3_Model_Inductives_GenRecRules_25
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Kernel_ExprOps CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error
  CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_IndFrame_1
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Kernel_Name_1 CLT_Kernel_Level
  CL_Verify_Subst_1 CL3_Model_Inductives_GenRuleFree_1 CL3_Model_Inductives_GenRuleFree_2
  CL3_Model_Inductives_GenRuleFree_3 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Model_Inductives_TargetRuleData_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18
  CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21
  CL3_Model_Inductives_GenRecRules_22 CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_GenRecRules_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ih_mem_oel[local]:
  MEM x xs <=> ?k. oEL k xs = SOME x
Proof
  simp [MEM_EL,oEL_EQ_EL] >> metis_tac []
QED

Theorem ih_map_oel[local]:
  oEL k (MAP f xs) = OPTION_MAP f (oEL k xs)
Proof
  simp [oEL_THM,EL_MAP] >> rw [] >> simp []
QED

Theorem ih_find[local]:
  !xs. FIND P xs = SOME x ==> MEM x xs /\ P x
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs []
QED

Theorem ih_getD_erase[local]:
  MAP (f:CL_Expr -> CL_Expr) xs = MAP f ys ==> !k d. f (CL_List_getD xs k d) = f (CL_List_getD ys k d)
Proof
  strip_tac >> rpt gen_tac >>
  qpat_x_assum `MAP _ xs = MAP _ ys` (mp_tac o AP_TERM ``oEL k : CL_Expr list -> CL_Expr option``) >> simp [ih_map_oel] >>
  Cases_on `oEL k xs` >> Cases_on `oEL k ys` >>
  simp [CL_List_getD_def,CL_Option_getD_def]
QED

Theorem ih_open_vars[local]:
  CL_openPisAtFvars n e d = SOME (xs,res) ==>
  !x. MEM x xs ==> ?i ty. x = CL_Expr_fvar i ty
Proof
  strip_tac >> simp [ih_mem_oel] >> rpt strip_tac >>
  drule_all CL_openPisAtFvars_index >> metis_tac []
QED

Theorem ih_parts_vars[local]:
  CL_ClassGen_ihParts g t tele w d = SOME (xs,idx) ==>
  !x. MEM x xs ==> ?i ty. x = CL_Expr_fvar i ty
Proof
  simp [CL_ClassGen_ihParts_def] >> Cases_on `CL_openPisAtFvars tele w d` >> simp [] >>
  PairCases_on `x` >> simp [] >> metis_tac [ih_open_vars]
QED

Theorem ih_erase_fvar[local]:
  CL_Model_eraseFVars (CL_Expr_fvar i ty) = CL_Model_F0
Proof
  simp [CL_Model_eraseFVars_def,CL_Expr_replaceFVars_def,CL_Option_getD_def]
QED

Theorem ih_map_vars[local]:
  !xs. (!x. MEM x xs ==> ?i ty. x = CL_Expr_fvar i ty) ==>
       MAP CL_Model_eraseFVars xs = REPLICATE (LENGTH xs) CL_Model_F0
Proof
  Induct >> simp [] >> rw [] >> metis_tac [ih_erase_fvar]
QED

Theorem ih_field_erase[local]:
  CL_openPisAtFvars n e d = SOME (xs,res) /\ k < n ==>
  CL_Model_eraseFVars (CL_List_getD xs k CL_instInhabitedExpr) = CL_Model_F0
Proof
  strip_tac >> drule CL_Verify_openPisAtFvars_length >> strip_tac >>
  `oEL k xs = SOME (EL k xs)` by simp [oEL_THM] >>
  drule_all CL_openPisAtFvars_index >> strip_tac >>
  simp [CL_List_getD_def,CL_Option_getD_def,ih_erase_fvar]
QED

Theorem ih_slot[local]:
  CL_Model_genSlotOf g c name = SOME s /\ s < LENGTH g.slots ==>
  ?ihs. oEL s g.slots = SOME (CL_ClassSlot_minor c name ihs)
Proof
  simp [CL_Model_genSlotOf_def] >> strip_tac >>
  drule ih_find >> simp [CL_List_getD_def,CL_Option_getD_def,oEL_THM] >>
  Cases_on `EL s g.slots` >> simp []
QED

Theorem ih_ctor_cv[local]:
  CL_ClassCtorRun mode FF env p tys rd Ms c ctor x e e0 s ihs fvs oo ==> x.cv = FST ctor
Proof
  simp [CL_ClassCtorRun_def] >> strip_tac >>
  pop_assum (mp_tac o AP_TERM ``\x:CL_ClassCtor. x.cv``) >> simp []
QED

(* The two theories expose the same fvar type projection. *)
Theorem ih_fvar_bridge[local]:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases_on `e` >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

Theorem ih_binders_erase[local]:
  LENGTH bl = LENGTH xs /\
  MAP (\x. CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) xs =
    MAP (\x. CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) ys /\
  (!k b x. oEL k bl = SOME b ==> oEL k xs = SOME x ==>
     CL_Expr_ErasedEq b (CL_Expr_fvarTypeD x)) /\
  (!y. MEM y (MAP (CL_ClassGen_binder g) ys) ==> CL_Model_CBNF env y) ==>
  !b. MEM b bl ==> CL_Model_CBNF env b
Proof
  strip_tac >>
  `LENGTH xs = LENGTH ys` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o AP_TERM ``LENGTH : CL_Expr list -> num``) >> simp []) >>
  rpt strip_tac >>
  `?k. oEL k bl = SOME b` by metis_tac [ih_mem_oel] >>
  `k < LENGTH bl` by fs [oEL_EQ_EL] >>
  `oEL k xs = SOME (EL k xs) /\ oEL k ys = SOME (EL k ys)` by simp [oEL_THM] >>
  `CL_Expr_ErasedEq b (CL_Expr_fvarTypeD (EL k xs))` by metis_tac [] >>
  `CL_Model_eraseFVars (CL_Expr_fvarTypeD (EL k xs)) =
   CL_Model_eraseFVars (CL_Expr_fvarTypeD (EL k ys))` by
    (qpat_x_assum `MAP _ xs = MAP _ ys` (mp_tac o AP_TERM ``oEL k : CL_Expr list -> CL_Expr option``) >> simp [ih_map_oel]) >>
  `MEM (CL_ClassGen_binder g (EL k ys)) (MAP (CL_ClassGen_binder g) ys)` by
    (simp [MEM_MAP] >> metis_tac [ih_mem_oel]) >>
  `CL_Model_CBNF env (CL_ClassGen_binder g (EL k ys))` by
    (qpat_x_assum `!y. MEM y (MAP _ ys) ==> _` irule >> simp []) >>
  qpat_x_assum `CL_Model_eraseFVars (CL_Expr_fvarTypeD (EL k xs)) = _` (fn h =>
    qpat_x_assum `CL_Expr_ErasedEq b _` (fn he =>
      ASSUME_TAC (TRANS (MATCH_MP CL_Model_eraseFVars_of_erasedEq he) h))) >>
  qpat_x_assum `CL_Model_eraseFVars b = _` (fn he =>
    ASSUME_TAC he >> PURE_REWRITE_TAC [CL_Model_CBNF_def,he]) >>
  qpat_x_assum `CL_Model_CBNF env (CL_ClassGen_binder g (EL k ys))`
    (mp_tac o REWRITE_RULE [CL_Model_CBNF_def,CL_ClassGen_binder_def]) >>
  simp [ih_fvar_bridge]
QED

Theorem ih_call_erase[local]:
  LENGTH ds = LENGTH as0 /\
  MAP CL_Model_eraseFVars as0 = MAP CL_Model_eraseFVars as1 /\
  (!k d a. oEL k ds = SOME d ==> oEL k as0 = SOME a ==> CL_Expr_ErasedEq d a) /\
  (!a. MEM a as1 ==> CL_Model_CBNF env a) ==>
  !d. MEM d ds ==> CL_Model_CBNF env d
Proof
  strip_tac >>
  `LENGTH as0 = LENGTH as1` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o AP_TERM ``LENGTH : CL_Expr list -> num``) >> simp []) >>
  rpt strip_tac >>
  `?k. oEL k ds = SOME d` by metis_tac [ih_mem_oel] >>
  `k < LENGTH ds` by fs [oEL_EQ_EL] >>
  `oEL k as0 = SOME (EL k as0) /\ oEL k as1 = SOME (EL k as1)` by simp [oEL_THM] >>
  `CL_Model_eraseFVars (EL k as0) = CL_Model_eraseFVars (EL k as1)` by
    (qpat_x_assum `MAP _ as0 = MAP _ as1` (mp_tac o AP_TERM ``oEL k : CL_Expr list -> CL_Expr option``) >> simp [ih_map_oel]) >>
  `CL_Expr_ErasedEq d (EL k as0)` by metis_tac [] >>
  `CL_Model_CBNF env (EL k as1)` by metis_tac [ih_mem_oel] >>
  qpat_x_assum `CL_Expr_ErasedEq d _` (strip_assume_tac o MATCH_MP CL_Model_eraseFVars_of_erasedEq) >>
  fs [CL_Model_CBNF_def]
QED

Theorem ih_getD_some[local]:
  !xs i x. oEL i xs = SOME x ==> !d. CL_List_getD xs i d = x
Proof
  simp [CL_List_getD_def,CL_Option_getD_def]
QED

Theorem ih_mem_at[local]:
  !k xs x. oEL k xs = SOME x ==> MEM x xs
Proof
  metis_tac [ih_mem_oel]
QED

(* Lean: ConLeche.Model.genIhFree_run  Model_Inductives_GenRecRules.lean:1536 *)
Theorem CL_Model_genIhFree_run:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun mode FF fe1 env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 (CL_mkFEnv envC) p nb pos block out R) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (?(iT:CL_Name).
                CL_Env_findQ envC (FST ctor).name =
                  SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (!(rhs:CL_Expr).
                oEL i (FST (SND r)) = SOME rhs ==>
                CL_Model_GenIhFree envC out
                  (CL_GenRecRun_g mode FF fe1 env1 (CL_mkFEnv envC) p nb pos block out R)
                  (FST (SND R))
                  j
                  i))))
Proof
  rpt strip_tac >>
  `CL_FEnv_ok (CL_mkFEnv envC)` by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_Model_genFrameAt >> rpt strip_tac >>
  drule_all CL_genRuleAt >> rpt strip_tac >>
  rename1 `CL_Model_genCtorAt _ _ j i = x` >>
  rename1 `oEL j (FST (SND R)).recCls = SOME cls` >>
  `c = cls` by metis_tac [optionTheory.SOME_11] >>
  qpat_x_assum `c = cls` SUBST_ALL_TAC >>
  `CL_Model_genClsOf (FST (SND R)) j = cls` by
    simp [CL_Model_genClsOf_def,CL_List_getD_def,CL_Option_getD_def] >>
  `x' = x` by
    (qpat_x_assum `oEL i (CL_List_getD _ cls []) = SOME x'`
       (strip_assume_tac o MATCH_MP ih_getD_some) >>
     qpat_x_assum `CL_Model_genCtorAt _ _ j i = x` mp_tac >>
     simp [CL_Model_genCtorAt_def]) >>
  qpat_x_assum `x' = x` SUBST_ALL_TAC >>
  qabbrev_tac `g = CL_GenRecRun_g mode FF fe1 env1 (CL_mkFEnv envC) p nb pos block out R` >>
  qpat_x_assum `CL_Model_genCtorAt g _ j i = x`
    (fn h => REWRITE_TAC [CL_Model_GenIhFree_def,h] >> ASSUME_TAC h) >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `l < LENGTH (CL_ClassCtor_recs x)` >>
  `rhs = gen` by fs [CL_ClassRuleRun_def] >>
  drule_all CL_Model_genRule_shapeD >> disch_then strip_assume_tac >>
  rename1 `CL_Model_genSlotOf g cls x.cv.name = SOME s` >>
  `CL_Model_genRuleArgs out (LENGTH g.pre + x.nF) j i = CL_Expr_getAppArgs body` by
    (qpat_x_assum `CL_Model_tgtRhsOf out j i = rhs` (fn h =>
       qpat_x_assum `CL_Model_openLamsM _ rhs 0 = SOME (bs,body)` (fn hop =>
         SIMP_TAC (srw_ss()) [CL_Model_genRuleArgs_def,CL_Option_getD_def,h,hop]))) >>
  `?q. oEL l (CL_ClassCtor_recs x) = SOME q` by simp [oEL_THM] >>
  qpat_x_assum `!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _`
    (qspecl_then [`l`,`q`] mp_tac) >> simp [] >> disch_then strip_assume_tac >>
  `CL_List_getD (CL_ClassCtor_recs x) l (0,(0,0)) = q` by
    simp [CL_List_getD_def,CL_Option_getD_def] >>
  fs [] >>
  `(CL_mkFEnv envC).env = envC` by simp [CL_mkFEnv_def,CL_FEnv_ofParts_def] >>
  rename1 `CL_ClassRecTyRun _ _ _ _ _ _ cls (FST r) gty` >>
  `CL_Model_CBNF envC gty` by
    (irule CL_Model_constsBound_eraseFVars >> irule CL_Verify_constsBound_of_constsResolve >>
     ` (FST r).type = gty` by metis_tac [CL_ClassRecTyRun_type_eq] >>
     `CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv envC) (FST r) = CL_Except_ok ()` by
       fs [CL_ClassRecTyRun_def] >>
     drule CL_classConstOk_inv >> simp []) >>
  `CL_classGenRecTy g cls = SOME gty` by fs [CL_ClassRecTyRun_def] >>
  drule_all CL_classGenRecTy_spec >> disch_then strip_assume_tac >>
  `!T0. MEM T0 g.pre ==> CL_Model_CBNF envC T0` by
    (fs [] >> drule CL_Model_CBNF_closeTelescope >> simp []) >>
  drule_all ih_slot >> strip_tac >>
  drule_all CL_ClassGen_prefixBinders_minor >> disch_then strip_assume_tac >>
  rename1 `CL_ClassGen_minorTy g cls xx (g.nP + s) = SOME minorTm` >>
  `CL_Model_CBNF envC minorTm` by
    (qpat_x_assum `!T0. MEM T0 g.pre ==> CL_Model_CBNF envC T0` irule >>
     simp [ih_mem_oel] >> qexists_tac `g.nP + s` >> simp []) >>
  `xx = x` by
    (qpat_x_assum `FIND _ _ = SOME xx` (strip_assume_tac o MATCH_MP ih_find) >>
     `?ii. oEL ii (CL_List_getD g.ctors cls []) = SOME xx` by metis_tac [ih_mem_oel] >>
     pop_assum mp_tac >> qunabbrev_tac `g` >> strip_tac >>
     drule_all CL_Model_genClassCtorAt >> disch_then strip_assume_tac >>
     `oEL ii (SND (SND (SND r))) = SOME ctor'` by
       fs [CL_GenRecRun_g_def,CL_genRecGen_def] >>
     `xx.cv = FST ctor'` by (drule ih_ctor_cv >> simp []) >>
     `?it. CL_Env_findQ envC (FST ctor).name =
          SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) it)` by
       metis_tac [] >>
     `?it. CL_Env_findQ envC (FST ctor').name =
          SOME (CL_ConstantInfo_ctorInfo (FST ctor') (CL_tgtMajorsOf out j).nPc (SND ctor') it)` by
       metis_tac [] >>
     `(FST ctor').name = (FST ctor).name` by
       (qpat_x_assum `(\z:CL_ClassCtor. z.cv.name = x.cv.name) xx` mp_tac >> simp []) >>
     `ctor' = ctor` by
       (qpat_x_assum `CL_Env_findQ envC (FST ctor').name = _` (fn hp =>
        qpat_x_assum `CL_Env_findQ envC (FST ctor).name = _` (fn h =>
        qpat_x_assum `(FST ctor').name = (FST ctor).name` (fn hn =>
          mp_tac (TRANS (SYM (REWRITE_RULE [hn] hp)) h)))) >>
        simp [] >> metis_tac [PAIR]) >>
     qpat_x_assum `ctor' = ctor` SUBST_ALL_TAC >> fs [] >>
     metis_tac [CL_Model_classCtorRun_unique]) >>
  qpat_x_assum `xx = x` SUBST_ALL_TAC >>
  `(bl',call') = (bl,call)` by
    (qpat_x_assum `CL_Model_openLamsM _ _ _ = SOME (bl',call')` mp_tac >>
     qpat_x_assum `CL_Model_openLamsM _ _ _ = SOME (bl,call)` mp_tac >> simp []) >>
  fs [PAIR_EQ] >>
  drule CL_Model_minorTy_spec' >> disch_then strip_assume_tac >>
  qpat_x_assum `!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _`
    (qspecl_then [`l`,`q`] mp_tac) >> simp [] >> disch_then strip_assume_tac >>
  rename1 `CL_targetPiDomsWith fvMinor x.tyN = SOME ws'` >>
  rename1 `CL_targetPiDomsWith fvMain x.tyN = SOME ws` >>
  `!v. MEM v ihs' ==> CL_Model_CBNF envC v` by
    (qpat_x_assum `minorTm = CL_closeTelescope _ _ _` SUBST_ALL_TAC >>
     qpat_x_assum `CL_Model_CBNF envC (CL_closeTelescope (_ ++ ihs') _ _)`
       (mp_tac o MATCH_MP CL_Model_CBNF_closeTelescope) >> simp [MEM_APPEND]) >>
  qpat_x_assum `oEL l ihs' = SOME _` (fn at =>
    qpat_x_assum `!v. MEM v ihs' ==> CL_Model_CBNF envC v` (fn hc =>
      strip_assume_tac (REWRITE_RULE [CL_Model_CBNF_mkAppN]
        (MATCH_MP CL_Model_CBNF_closeTelescope
          (MATCH_MP (SPEC (rand (rhs (concl at))) hc) (MATCH_MP ih_mem_at at)))))) >>
  `MAP CL_Model_eraseFVars ws = MAP CL_Model_eraseFVars ws'` by
    (irule CL_Model_targetPiDomsWith_erase >>
     metis_tac [ih_open_vars,CL_Verify_openPisAtFvars_length]) >>
  `CL_Model_eraseFVars (CL_List_getD ws (FST q) CL_instInhabitedExpr) =
   CL_Model_eraseFVars (CL_List_getD ws' (FST q) CL_instInhabitedExpr)` by
    (qpat_x_assum `MAP CL_Model_eraseFVars ws = MAP CL_Model_eraseFVars ws'`
      (qspecl_then [`FST q`,`CL_instInhabitedExpr`] ACCEPT_TAC o MATCH_MP ih_getD_erase)) >>
  drule_all CL_Model_ihParts_erase >> strip_tac >>
  `LENGTH xs = LENGTH xs'` by
    (qpat_x_assum `MAP _ xs = MAP _ xs'` (mp_tac o AP_TERM ``LENGTH : CL_Expr list -> num``) >> simp []) >>
  conj_tac
  >- (rpt strip_tac >> irule ih_binders_erase >> qexistsl_tac [`bl`,`g`,`xs`,`xs'`] >> simp [ih_fvar_bridge] >>
      qpat_x_assum `!k b y. oEL k _ = SOME b ==> oEL k xs = SOME y ==> _` mp_tac >>
      simp [ih_fvar_bridge]) >>
  `FST q < x.nF` by
    (PairCases_on `q` >> fs [CL_ClassCtor_recs_def] >>
     metis_tac [ih_mem_oel,CL_ClassGen_recs_mem]) >>
  `CL_Model_eraseFVars (CL_Expr_mkAppN (CL_List_getD fvMain (FST q) CL_instInhabitedExpr) xs) =
   CL_Model_eraseFVars (CL_Expr_mkAppN (CL_List_getD fvMinor (FST q) CL_instInhabitedExpr) xs')` by
    (simp [CL_Model_eraseFVars_mkAppN] >>
     metis_tac [ih_field_erase,ih_parts_vars,ih_map_vars]) >>
  `MAP CL_Model_eraseFVars (idx ++ [CL_Expr_mkAppN (CL_List_getD fvMain (FST q) CL_instInhabitedExpr) xs]) =
   MAP CL_Model_eraseFVars (idx' ++ [CL_Expr_mkAppN (CL_List_getD fvMinor (FST q) CL_instInhabitedExpr) xs'])` by simp [] >>
  rpt strip_tac >> irule ih_call_erase >>
  qexistsl_tac [`idx ++ [CL_Expr_mkAppN (CL_List_getD fvMain (FST q) CL_instInhabitedExpr) xs]`,
                `idx' ++ [CL_Expr_mkAppN (CL_List_getD fvMinor (FST q) CL_instInhabitedExpr) xs']`,
                `DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)`] >> simp [] >>
  qpat_x_assum `!k z a. oEL k (DROP _ _) = SOME z ==> _` mp_tac >> simp []
QED
