Theory CL3_Model_Inductives_GenClsSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error
  CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CL_Verify_Denote_IndFrame_1 CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1 CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CL_Verify_Subst_1 CL_Model_OpenedCtx_1 CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_GenRecPreRun_1
  CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3 CL3_Model_Inductives_GenRecPreRun_4
  CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6 CL3_Model_Inductives_GenRecPreRun_7
  CL3_Model_Inductives_GenRecPreRun_8 CL3_Model_Inductives_GenRecPreRun_9 CL3_Model_Inductives_GenRecPreRun_10
  CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenClsSem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genBind_type_at[local]:
  oEL c out = SOME (cv, (m, rhss)) ==>
  (FST (EL c (CL_tgtRs out))).type = cv.type
Proof
  rewrite_tac [oEL_EQ_EL, CL_tgtRs_def] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) >>
  asm_simp_tac bool_ss [EL_MAP, pairTheory.FST]
QED

Theorem genBind_entries[local]:
  LENGTH fvs = LENGTH nds /\
  (!i x nd. oEL i fvs = SOME x ==> oEL i nds = SOME nd ==>
     CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd) /\
  (!i x. oEL i fvs = SOME x ==>
     ?q. oEL i rds = SOME q /\
       CL_Verify_denote ac env psi i (CL_Expr_fvarTypeD x) = SOME q) ==>
  !i nd. oEL i nds = SOME nd ==>
    CL_Verify_denote ac env psi i nd =
       SOME (CL_List_getD rds i CL_Term_instInhabitedTerm)
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `oEL i fvs = SOME (EL i fvs)` by fs [oEL_EQ_EL] >>
  `CL_Expr_ErasedEq (CL_Expr_fvarTypeD (EL i fvs)) nd` by (
    qpat_assum `!i x nd. _` (qspecl_then [`i`,`EL i fvs`,`nd`] mp_tac) >>
    simp []) >>
  qpat_x_assum `!i x. oEL i fvs = SOME x ==> ?q. _`
    (qspecl_then [`i`,`EL i fvs`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  qpat_assum `CL_Expr_ErasedEq _ _` (fn th =>
    qspec_then `i` mp_tac (MATCH_MP
      (Q.SPECL [`ac`,`env`,`psi`] CL_Verify_denote_erasedEq) th)) >>
  simp [CL_List_getD_def, CL_Option_getD_def] >>
  Cases_on `CL_Verify_denote ac env psi i nd` >> simp []
QED

Theorem genBind_oEL_APPEND[local]:
  oEL n (xs ++ ys) =
    if n < LENGTH xs then oEL n xs else oEL (n - LENGTH xs) ys
Proof
  Cases_on `n < LENGTH xs`
  >- (`n < LENGTH xs + LENGTH ys` by decide_tac >>
      asm_rewrite_tac [oEL_THM, LENGTH_APPEND, EL_APPEND_EQN]) >>
  `(n < LENGTH xs + LENGTH ys) <=> n - LENGTH xs < LENGTH ys` by decide_tac >>
  asm_rewrite_tac [oEL_THM, LENGTH_APPEND, EL_APPEND_EQN]
QED

Theorem genBind_oEL_MAP[local]:
  oEL n (MAP f xs) = OPTION_MAP f (oEL n xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Model.genRun_binders  Model_Inductives_GenClsSem.lean:142 *)
Theorem CL_Model_genRun_binders:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block
         out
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
       CL_ClassGenScoped
         (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos
            block
            out
            R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(psi:CL_Name -> num) (c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (?(cls:num) (ty:CL_Expr) (ifs:CL_Expr list) (body:CL_Expr).
                CL_Model_genClsOf (FST (SND R)) c = cls /\
                CL_Model_tgtMajor out c =
                  CL_List_getD
                    (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out R).cls
                    cls
                    CL_instInhabitedTargetMajor /\
                CL_instPisWith (CL_Model_tgtMajor out c).ds
                  (CL_List_getD
                     (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out R).formerTys
                     cls
                     CL_instInhabitedExpr) =
                  SOME ty /\
                CL_openPisAtFvars (CL_Model_tgtMajor out c).nIdx ty (CL_BlockShape_rulePrefixAt p c) =
                  SOME (ifs, body) /\
                LENGTH ifs = (CL_Model_tgtMajor out c).nIdx /\
                CL_BlockShape_rulePrefixAt p c =
                  LENGTH
                    (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out R).pre /\
                CL_BlockShape_majorIdxAt p c =
                  CL_BlockShape_rulePrefixAt p c + (CL_Model_tgtMajor out c).nIdx /\
                LENGTH (CL_Model_blockRecRdsAV (FST mpC) envC p (CL_tgtRs out) psi c) =
                  CL_BlockShape_rulePrefixAt p c + (CL_Model_tgtMajor out c).nIdx + 1 /\
                (!(k:num) (x:CL_Expr).
                   oEL k ifs = SOME x ==>
                   CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt p c + k)
                     (CL_Expr_fvarTypeD x) =
                     SOME
                       (CL_List_getD (CL_Model_blockRecRdsAV (FST mpC) envC p (CL_tgtRs out) psi c)
                          (CL_BlockShape_rulePrefixAt p c + k)
                          CL_Term_instInhabitedTerm)) /\
                CL_Verify_denote (FST mpC) envC psi
                  (CL_BlockShape_rulePrefixAt p c + (CL_Model_tgtMajor out c).nIdx)
                  (CL_Expr_mkAppN
                     (CL_Expr_const (CL_Model_tgtMajor out c).ind (CL_Model_tgtMajor out c).lvls)
                     ((CL_Model_tgtMajor out c).ds ++ ifs)) =
                  SOME
                    (CL_List_getD (CL_Model_blockRecRdsAV (FST mpC) envC p (CL_tgtRs out) psi c)
                       (CL_BlockShape_rulePrefixAt p c + (CL_Model_tgtMajor out c).nIdx)
                       CL_Term_instInhabitedTerm) /\
                (?(fvs:CL_Expr list) (oo:CL_Expr).
                   CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1) (FST (EL c (CL_tgtRs out))).type 0 =
                     SOME (fvs, oo) /\
                   (!(i:num) (x:CL_Expr) (nd:CL_Expr).
                      oEL i fvs = SOME x ==>
                      oEL i
                        ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out R).pre ++
                           MAP
                             (CL_ClassGen_binder
                                (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1
                                   (CL_mkFEnv envC)
                                   p
                                   nestedBit
                                   pos
                                   block
                                   out
                                   R))
                             ifs ++
                           [CL_Expr_mkAppN
                              (CL_Expr_const (CL_Model_tgtMajor out c).ind (CL_Model_tgtMajor out c).lvls)
                              ((CL_Model_tgtMajor out c).ds ++ ifs)]) =
                        SOME nd ==>
                      CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`FF`,`env1`,`envC`,`p`,`nestedBit`,`pos`,`block`,`out`,`R`]
      mp_tac (MATCH_MP CL_Model_genRun_storedTy th)) >>
  asm_rewrite_tac [] >>
  disch_then (qspec_then `mpC` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`psi`,`c`] mp_tac) >> asm_rewrite_tac [] >>
  strip_tac >>
  `(FST (EL c (CL_tgtRs out))).type = gty` by (
    qspecl_then [`FF`,`env1`,`envC`,`p`,`nestedBit`,`pos`,`block`,`out`,`R`]
      mp_tac CL_Model_genRun_at >> asm_rewrite_tac [] >>
    disch_then (qspec_then `c` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    `cvG.type = gty` by (
      qpat_x_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _` mp_tac >>
      simp [CL_ClassRecTyRun_def] >> strip_tac >>
      `x1 = gty` by metis_tac [optionTheory.SOME_11] >> fs []) >>
    drule genBind_type_at >> simp []) >>
  qabbrev_tac `g = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1
                      (CL_mkFEnv envC) p nestedBit pos block out R` >>
  qabbrev_tac `m = CL_Model_tgtMajor out c` >>
  qabbrev_tac `rds = CL_Model_blockRecRdsAV (FST mpC) envC p (CL_tgtRs out) psi c` >>
  `?ifs maj. CL_ClassGen_major g cls (LENGTH g.pre) = SOME (ifs, maj) /\
    LENGTH ifs = m.nIdx /\
    gty = CL_closeTelescope (g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) 0
      (CL_Expr_mkAppN (CL_ClassGen_motVar g cls)
        (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj])) /\
    (!e. MEM e (g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) ==>
      CL_Expr_looseBVarsBounded 0 e) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_mkAppN (CL_ClassGen_motVar g cls)
      (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj]))` by (
    drule_then drule CL_classGenRecTy_spec >>
    asm_rewrite_tac [] >>
    qpat_assum `m = CL_List_getD _ _ _` (fn th => simp [GSYM th])) >>
  drule_then strip_assume_tac CL_ClassGen_major_inv >>
  qabbrev_tac `nds = g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]` >>
  qabbrev_tac `bd = CL_Expr_mkAppN (CL_ClassGen_motVar g cls)
      (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj])` >>
  `LENGTH nds = LENGTH g.pre + m.nIdx + 1` by simp [Abbr`nds`] >>
  `?fvs oo. CL_openPisAtFvars (LENGTH nds) gty 0 = SOME (fvs, oo) /\
    (!i x nd. oEL i fvs = SOME x ==> oEL i nds = SOME nd ==>
       CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd)` by (
    `CL_Expr_ErasedEq gty (CL_closeTelescope nds 0 bd)` by
      asm_rewrite_tac [CL_Expr_ErasedEq_rfl] >>
    qspecl_then [`nds`,`0`,`bd`,`gty`] mp_tac CL_Model_open_of_erasedEq_closeTelescope >>
    asm_rewrite_tac [] >> metis_tac []) >>
  `LENGTH fvs = LENGTH nds` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `LENGTH rds = LENGTH nds /\
   (!i x. oEL i fvs = SOME x ==> ?q. oEL i rds = SOME q /\
       CL_Verify_denote (FST mpC) envC psi i (CL_Expr_fvarTypeD x) = SOME q)` by (
    qpat_assum `CL_openPisAtFvars (LENGTH nds) gty 0 = _`
      (fn th => mp_tac (MATCH_MP CL_Model_denote_openPis th)) >>
    disch_then (qspecl_then [`FST mpC`,`envC`,`psi`,
      `CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi c`] mp_tac) >>
    asm_rewrite_tac [ADD_CLAUSES] >> strip_tac >>
    `CL_Semantics_stripPisAV (LENGTH nds)
       (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi c) =
       SOME (rds, CL_Model_blockRecConclAV (FST mpC) envC p (CL_tgtRs out) psi c)` by (
      qpat_assum `m = CL_List_getD _ _ _` (fn th => fs [GSYM th])) >>
    `pps = rds` by metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
    fs []) >>
  `!i nd. oEL i nds = SOME nd ==>
    CL_Verify_denote (FST mpC) envC psi i nd =
       SOME (CL_List_getD rds i CL_Term_instInhabitedTerm)` by (
    rpt gen_tac >> disch_tac >> irule genBind_entries >>
    qexistsl_tac [`fvs`,`nds`] >> asm_rewrite_tac []) >>
  qexistsl_tac [`cls`,`ty`,`ifs`,`body`] >>
  qpat_assum `m = CL_List_getD _ _ _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [GSYM th]) >>
    REWRITE_TAC [GSYM th]) >>
  asm_rewrite_tac [] >>
  `CL_BlockShape_majorIdxAt p c + 1 = LENGTH nds` by metis_tac [] >>
  `CL_BlockShape_majorIdxAt p c = LENGTH g.pre + m.nIdx` by decide_tac >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum irule >>
      `k < LENGTH ifs` by fs [oEL_EQ_EL] >>
      simp [Abbr`nds`, GSYM APPEND_ASSOC, genBind_oEL_APPEND, genBind_oEL_MAP,
            CL_ClassGen_binder_def] >>
      Cases_on `x` >>
      simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
            CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def])
  >- (qpat_assum `maj = CL_Expr_mkAppN _ _` (fn th => REWRITE_TAC [GSYM th]) >>
      first_x_assum irule >>
      simp [Abbr`nds`, genBind_oEL_APPEND, oEL_def])
  >- (qexistsl_tac [`fvs`,`oo`] >> conj_tac
      >- (qpat_assum `CL_openPisAtFvars (LENGTH nds) gty 0 = _` (fn hop =>
            qpat_assum `LENGTH nds = _` (fn hn =>
              qpat_assum `gty = CL_closeTelescope _ _ _` (fn hty =>
                ACCEPT_TAC (REWRITE_RULE [hn, hty] hop))))) >>
      qpat_assum `maj = CL_Expr_mkAppN _ _` (fn th => REWRITE_TAC [GSYM th]) >>
      fs [Abbr`nds`])
QED
