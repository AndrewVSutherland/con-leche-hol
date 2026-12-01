Theory CL3_Model_Inductives_GenRecRules_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CL_Verify_Denote_ErasedEq_1
  CLT_Kernel_ExprOps CLT3_Kernel_FEnv CL_Kernel_ExprOps_1 CL_Verify_Subst_1 CLT_Verify_Denote
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18
  CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genIhd_option_some[local]:
  !x d. CL_Option_getD (SOME x) d = x
Proof
  simp [CL_Option_getD_def]
QED

Theorem genIhd_getD_some[local]:
  !l k x d. oEL k l = SOME x ==> CL_List_getD l k d = x
Proof
  simp [CL_List_getD_def, CL_Option_getD_def]
QED

Theorem genIhd_dropLast_take[local]:
  !ls. CL_List_dropLast ls = TAKE (LENGTH ls - 1) ls
Proof
  Induct >> simp [CL_List_dropLast_def] >>
  Cases_on `ls` >> fs [CL_List_dropLast_def, TAKE_def]
QED

Theorem genIhd_denote_parts[local]:
  !acval env psi d cs idx a.
    LENGTH cs = LENGTH idx + 1 ==>
    (!k z b. oEL k cs = SOME z ==> oEL k (idx ++ [a]) = SOME b ==>
             CL_Expr_ErasedEq z b) ==>
    MAP (\e. CL_Option_getD (CL_Verify_denote acval env psi d e)
                            CL_Term_instInhabitedTerm) (CL_List_dropLast cs) =
    MAP (\e. CL_Option_getD (CL_Verify_denote acval env psi d e)
                            CL_Term_instInhabitedTerm) idx /\
    CL_Verify_denote acval env psi d (CL_Model_GenRuleSyn_getLastD cs CL_instInhabitedExpr) =
    CL_Verify_denote acval env psi d a
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  `LENGTH idx < LENGTH cs` by intLib.ARITH_TAC >>
  `LENGTH cs - 1 = LENGTH idx` by intLib.ARITH_TAC >>
  conj_tac
  >- (simp [genIhd_dropLast_take, LIST_EQ_REWRITE, LENGTH_TAKE_EQ] >>
      rpt strip_tac >> rename1 `k < LENGTH _` >> simp [EL_MAP, LENGTH_TAKE_EQ, EL_TAKE] >>
      `k < LENGTH cs` by intLib.ARITH_TAC >>
      qpat_x_assum `!k z b. _` (qspecl_then [`k`, `EL k cs`, `EL k idx`] mp_tac) >>
      simp [oEL_THM, EL_APPEND_EQN] >>
      disch_then (mp_tac o MATCH_MP (Q.SPECL [`acval`,`env`,`psi`] CL_Verify_denote_erasedEq)) >>
      simp [])
  >- (`cs <> []` by (CCONTR_TAC >> fs []) >>
      simp [CL_Model_GenRuleSyn_getLastD_def, LAST_EL, PRE_SUB1] >>
      irule CL_Verify_denote_erasedEq >>
      first_x_assum (qspecl_then [`LENGTH idx`, `EL (LENGTH idx) cs`, `a`] mp_tac) >>
      simp [oEL_THM, EL_APPEND_EQN])
QED

(* Lean: ConLeche.Model.genIhdAV_eq_R  Model_Inductives_GenRecRules.lean:1289 *)
Theorem CL_Model_genIhdAV_eq_R:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(env1:CL_Env) (fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (!(rhs:CL_Expr).
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num).
                      CL_Model_genIhdAV acval env (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                        (FST (SND R))
                        psi
                        j
                        i =
                        CL_Model_genIhdR acval env out
                          (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                          (FST (SND R))
                          psi
                          j
                          i))))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `fe1` (Q.SPECL [`mode`,`FF`] CL_Model_genFrameAt)) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`env1`, `fe`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`p`, `nb`, `pos`, `block`, `out`, `R`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`j`, `r`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`i`, `ctor`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspec_then `rhs` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `cls` (qx_choose_then `x`
    (qx_choose_then `fvs` (qx_choose_then `res` strip_assume_tac)))) >>
  mp_tac (Q.SPECL [`mode`,`FF`,`fe1`,`env1`,`fe`,`p`,`nb`,`pos`,`block`,`out`,`R`] CL_genRuleAt) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`j`,`r`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`i`,`ctor`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspec_then `rhs` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `rc` (qx_choose_then `c` (qx_choose_then `x2`
    (qx_choose_then `gen` strip_assume_tac)))) >>
  qabbrev_tac `g = CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R` >>
  `c = cls` by metis_tac [optionTheory.SOME_11] >>
  qpat_x_assum `c = cls` SUBST_ALL_TAC >>
  `CL_Model_genClsOf (FST (SND R)) j = cls` by
    simp [CL_Model_genClsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  `x2 = x` by
    (qpat_assum `oEL i (CL_List_getD g.ctors cls []) = SOME x2`
        (qspec_then `CL_instInhabitedClassCtor` assume_tac o MATCH_MP genIhd_getD_some) >>
     qpat_x_assum `CL_Model_genCtorAt g _ j i = x` mp_tac >>
     simp [CL_Model_genCtorAt_def]) >>
  qpat_x_assum `x2 = x` SUBST_ALL_TAC >>
  `rhs = gen` by
    (qpat_x_assum `CL_ClassRuleRun _ _ _ _ _ _ gen rhs _ _ _` mp_tac >>
     simp [CL_ClassRuleRun_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `CL_classGenRule g _ _ cls x = SOME gen` (fn h =>
    mp_tac (ISPECL (tl (snd (strip_comb (lhs (concl h)))))
      (UNDISCH (Q.SPEC `g` CL_Model_genRule_shapeD))) ) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `gen` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `rhs` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `fvs2` (qx_choose_then `res2` (qx_choose_then `ws`
    (qx_choose_then `s` (qx_choose_then `bs` (qx_choose_then `body` strip_assume_tac)))))) >>
  Q.UNDISCH_THEN `rhs = gen` (K ALL_TAC) >>
  rpt (Q.UNDISCH_THEN `x.nF = SND ctor` (K ALL_TAC)) >>
  `CL_Model_genRuleArgs out (LENGTH g.pre + x.nF) j i = CL_Expr_getAppArgs body` by
    simp [CL_Model_genRuleArgs_def, CL_Option_getD_def] >>
  simp [CL_Model_genIhdAV_def, CL_Model_genIhdR_def, genIhd_option_some, LIST_EQ_REWRITE,
        LENGTH_COUNT_LIST] >>
  rpt strip_tac >> rename1 `k < LENGTH (CL_ClassCtor_recs x)` >>
  simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  qpat_x_assum `!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _`
    (qspecl_then [`k`,`EL k (CL_ClassCtor_recs x)`] mp_tac) >>
  impl_tac >- simp [oEL_THM] >>
  disch_then (qx_choose_then `rn` (qx_choose_then `xs` (qx_choose_then `idx`
    (qx_choose_then `bl` (qx_choose_then `call` strip_assume_tac))))) >>
  `CL_List_getD (CL_ClassCtor_recs x) k (0,0,0) = EL k (CL_ClassCtor_recs x)` by
    simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  `CL_Model_readLamBs acval env psi (LENGTH g.pre + x.nF) bl =
   CL_Model_readOpenedDoms acval env psi (LENGTH g.pre + x.nF) xs` by
    (irule CL_Model_readLamBs_eq_readOpened >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs [genIhd_option_some] >>
  mp_tac (Q.SPECL [`acval`, `env`, `psi`, `LENGTH g.pre + x.nF + LENGTH (xs:CL_Expr list)`,
                  `DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)`, `idx`,
                  `CL_Expr_mkAppN (CL_List_getD fvs2 (FST (EL k (CL_ClassCtor_recs x))) CL_instInhabitedExpr) xs`]
           genIhd_denote_parts) >>
  impl_tac >- simp [] >>
  impl_tac >- (first_assum ACCEPT_TAC ORELSE fs []) >>
  strip_tac >> fs []
QED

(* Lean: ConLeche.Model.genIhsAV_eq_R  Model_Inductives_GenRecRules.lean:1344 *)
Theorem CL_Model_genIhsAV_eq_R:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(env1:CL_Env) (fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (!(rhs:CL_Expr).
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (KK:num) (psi:CL_Name -> num).
                      CL_Model_genIhsAV acval env KK
                        (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                        (FST (SND R))
                        psi
                        j
                        i =
                        CL_Model_genIhsR acval env KK out
                          (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                          (FST (SND R))
                          psi
                          j
                          i))))))
Proof
  rpt strip_tac >> simp [CL_Model_genIhsAV_def, CL_Model_genIhsR_def] >>
  AP_TERM_TAC >> metis_tac [CL_Model_genIhdAV_eq_R]
QED
