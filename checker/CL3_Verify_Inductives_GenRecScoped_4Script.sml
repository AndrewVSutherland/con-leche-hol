Theory CL3_Verify_Inductives_GenRecScoped_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Kernel_Inductives_GenRec
  CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
  CL3_Verify_Inductives_NestNfScope_4 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16
  CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19
  CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22
  CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25
  CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28
  CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30 CL3_Verify_Cached_GenRecC_31
  CL3_Verify_Cached_GenRecC_32 CL3_Verify_Cached_GenRecC_33 CL3_Verify_Cached_GenRecC_34
  CL3_Verify_Cached_GenRecC_35 CL3_Verify_Cached_GenRecC_36 CL3_Verify_Cached_GenRecC_37
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
  CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Verify_Inductives_GenRecScoped_1 CL3_Verify_Inductives_GenRecScoped_2
  CL3_Verify_Inductives_GenRecScoped_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.genRun_tbl_scoped  Verify_Inductives_GenRecScoped.lean:555 *)
Theorem CL_genRun_tbl_scoped:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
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
    CL_EnvWF env1 ==>
    CL_EnvWF envC ==>
    (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(ctorList:(CL_ConstantVal # num) list). MEM ctorList (CL_BlockShape_memberCtors p) ==> (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_ScB 0 (FST c).type)) ==>
    CL_NfStScoped p.nP pos ==>
    (!(e:CL_NestCtorNf). MEM e (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs ==> CL_ScB p.nP e.ty)
Proof
  rpt (disch_tac ORELSE gen_tac) >>
  drule CL_genRun_ctx >> strip_tac >>
  drule CL_genRun_params >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`mode`, `FF`, `env1`, `envC`, `p`, `nestedBit`, `pos`, `block`, `out`, `R`]
    mp_tac CL_genRun_params_scb >> impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  qspecl_then [`mode`, `FF`, `env1`, `envC`, `p`, `nestedBit`, `pos`, `block`, `out`, `R`]
    mp_tac CL_genRun_Ms0 >> impl_tac >- first_assum ACCEPT_TAC >> ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >> disch_tac >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [CL_GenRecRun_def]) >>
  PairCases_on `R` >> fs[] >>
  `R2.nP = p.nP` by (
    qpat_x_assum `R2 = CL_BlockShape_nestCtx _ _ _`
      (mp_tac o AP_TERM ``\ctx:CL_NestCtx. ctx.nP``) >>
    simp[CL_BlockShape_nestCtx_def]) >>
  `CL_NestCtxOk R2 /\ CL_NestCtxB R2` by (
    qpat_x_assum `R2 = CL_BlockShape_nestCtx _ _ _`
      (fn th => ONCE_REWRITE_TAC [th]) >>
    irule CL_nestCtx_ok_of_envWF >> simp[]) >>
  `!x. MEM x R2.params ==> CL_ScB R2.nP x` by fs[] >>
  `!x. MEM x R2.params ==> CL_Expr_WScoped (CL_NestCtx_hiAt R2 0) x` by (
    `!x. MEM x R2.params ==> CL_ScB (CL_NestCtx_hiAt R2 0) x` by (
      rpt strip_tac >> irule CL_ScB_mono >> qexists_tac `R2.nP` >>
      simp[CL_NestCtx_hiAt_def] >> fs[]) >> fs[CL_ScB_def]) >>
  `!x. MEM x R3 ==> CL_Expr_WScoped (CL_NestCtx_hiAt R2 0) x` by (
    `!x. MEM x R2.params ==> CL_Expr_WScoped R2.nP x` by fs[CL_ScB_def] >>
    qspec_then `R2` mp_tac CL_nestHoles_ok >>
    ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
    disch_then (qspec_then `R3` mp_tac) >> simp[]) >>
  `!x. MEM x R2.params ==> ?i ty. x = CL_Expr_fvar i ty` by (
    simp[MEM_EL] >> rpt strip_tac >>
    qpat_x_assum `!i x. oEL i R2.params = SOME x ==> _`
      (qspecl_then [`n`, `EL n R2.params`] mp_tac) >> simp[oEL_THM] >> metis_tac[]) >>
  `!s. MEM s (CL_classSeeds R2 R3 R5) ==>
       !x. MEM x (FST s).ds ==> CL_ScB (CL_NestCtx_hiAt R2 0) x` by (
    gen_tac >> disch_tac >> drule CL_Cached_mem_classSeeds >> strip_tac >>
    qpat_x_assum `!M. MEM M R5 ==> _` (drule_then strip_assume_tac) >>
    `!y. MEM y M.ds ==> CL_Expr_fvarsBelow R2.nP y` by (
      rpt strip_tac >> irule CL_Expr_fvarB_le >> fs[] >> metis_tac[]) >>
    `!y. MEM y M.ds ==> CL_Expr_looseBVarsBounded 0 y` by fs[CL_ScB_def] >>
    rpt strip_tac >>
    qpat_x_assum `s = CL_nestSeedOf _ _ _ _ _ _` SUBST_ALL_TAC >>
    simp[CL_ScB_def] >> conj_tac >- (
      qspecl_then [`R2`, `R3`] mp_tac CL_nestSeedOf_ds >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- fs[] >>
      disch_then (qspecl_then [`M.ind`, `M.lvls`, `M.ds`, `M.nPc`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then `x` mp_tac) >> simp[]) >>
    qspecl_then [`R2`, `R3`] mp_tac CL_nestSeedOf_closed >>
    impl_tac >- first_assum ACCEPT_TAC >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`M.ind`, `M.lvls`, `M.ds`, `M.nPc`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  `!d e w. (CL_fueledOps mode FF).whnf env1 d e = CL_Except_ok w ==>
     CL_Expr_WScoped d e ==> CL_Expr_WScoped d w` by
      (simp[CL_fueledOps_def] >> metis_tac[CL_whnf_WScoped]) >>
  `!d e w. (CL_fueledOps mode FF).whnf env1 d e = CL_Except_ok w ==>
     CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w` by
      (simp[CL_fueledOps_def] >> metis_tac[CL_whnf_looseBVars]) >>
  `CL_NfStScoped R2.nP R6` by (
    qspecl_then [`CL_fueledOps mode FF`, `env1`, `R2`] mp_tac CL_nestSeeds_nfScoped >>
    ntac 5 (impl_tac >- first_assum ACCEPT_TAC) >>
    disch_then (qspecl_then [`CL_classSeeds R2 R3 R5`, `pos`, `R6`] mp_tac) >>
    ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> fs[]) >>
  qpat_x_assum `CL_NfStScoped _ R6`
    (mp_tac o Q.SPEC `e` o REWRITE_RULE [CL_NfStScoped_def]) >> simp[]
QED

(* Lean: ConLeche.genRun_ctor  Verify_Inductives_GenRecScoped.lean:594 *)
Theorem CL_genRun_ctor:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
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
    (!(c:num) (x:CL_ClassCtor). MEM x (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) c []) ==>
       (?(M:CL_TargetMajor) (ctor:CL_ConstantVal # num).
          oEL c (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME M /\
          MEM ctor M.ctors /\
          (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
             CL_ClassCtorRun mode FF (CL_mkFEnv envC).env p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p))
               (FST (SND R)) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c ctor x (FST x1) (FST (SND x1)) (FST (SND (SND x1)))
               (FST (SND (SND (SND x1)))) (FST (SND (SND (SND (SND x1))))) (SND (SND (SND (SND (SND x1))))) /\
             T)))
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_GenRecRun_def] >> strip_tac >>
  PairCases_on `R` >> fs[] >>
  drule CL_classesCtors_run >> simp[oEL_EQ_EL] >> strip_tac >>
  rpt gen_tac >> Cases_on `c < LENGTH R7` >>
  fs[CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  strip_tac >>
  qpat_x_assum `!i. i < LENGTH R7 ==> _`
    (qspec_then `c` mp_tac) >> simp[] >> strip_tac >>
  drule CL_classCtorsOf_run >> simp[oEL_EQ_EL] >> strip_tac >>
  qpat_x_assum `MEM x (EL c R8)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `EL j (EL c R8)` >>
  qpat_x_assum `!k. k < LENGTH (EL c R7).ctors ==> _` (qspec_then `j` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `EL j (EL c R7).ctors` >>
  rpt conj_tac >> gvs[] >> TRY (qexists_tac `x1`) >> metis_tac[MEM_EL]
QED

(* Lean: ConLeche.genRun_cls  Verify_Inductives_GenRecScoped.lean:615 *)
Theorem CL_genRun_cls:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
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
    CL_EnvWF envC ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(ctorList:(CL_ConstantVal # num) list). MEM ctorList (CL_BlockShape_memberCtors p) ==> (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_ScB 0 (FST c).type)) ==>
    (!(c:num) (M:CL_TargetMajor). oEL c (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME M ==>
       (!(x:CL_Expr). MEM x M.ds ==> CL_ScB p.nP x) /\
       (!(ctor:CL_ConstantVal # num). MEM ctor M.ctors ==> CL_ScB 0 (CL_targetCtorAt M (FST ctor))) /\
       (!(t:num). M.member = SOME t ==> t < LENGTH (CL_BlockShape_memberNames p)) /\
       (M.member = NONE ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps). CL_Env_findQ envC M.ind = SOME (CL_ConstantInfo_indInfo cv caps))) /\
       (!(e:CL_NestCtorNf). MEM e M.nfs ==> MEM e (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs))
Proof
  rpt (disch_tac ORELSE gen_tac) >>
  drule CL_genRun_Ms >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  qpat_x_assum `oEL c _ = SOME M0` (assume_tac o REWRITE_RULE [oEL_EQ_EL]) >>
  `MEM M0 (FST (SND (SND (SND (SND (SND R))))))` by metis_tac[MEM_EL] >>
  qspecl_then [`mode`, `FF`, `env1`, `envC`, `p`, `nestedBit`, `pos`, `block`, `out`, `R`]
    mp_tac CL_genRun_Ms0 >> impl_tac >- first_assum ACCEPT_TAC >> ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `M0` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  fs[CL_TargetMajor_component_equality, CL_targetCtorAt_def] >> metis_tac[]
QED
