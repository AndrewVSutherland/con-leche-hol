Theory CL3_Model_Inductives_GenClsSem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CL_Verify_InferLemmas_1 CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_IndFrame_1 CL_Verify_Shift_1 CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1
  CL_Verify_Denote_IndFrame_2 CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CL_Verify_Shift_2 CLT_Verify_Shift CL_Verify_Subst_1 CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_GenRecPins_1 CL3_Model_Inductives_GenRecPins_2 CL3_Model_Inductives_GenRecPins_3
  CL3_Model_Inductives_GenRecPins_4 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_ClassGenRead_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genCls_inst_graded  Model_Inductives_GenClsSem.lean:241 *)
Theorem CL_Model_genCls_inst_graded:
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
             (!(x:CL_Expr). MEM x (CL_Model_tgtMajor out c).ds ==> CL_ScB p.nP x) ==>
             p.nP <= CL_BlockShape_rulePrefixAt p c ==>
             (?(w:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt p c)
                  (CL_Expr_mkAppN
                     (CL_Expr_const (CL_Model_tgtMajor out c).ind (CL_Model_tgtMajor out c).lvls)
                     (CL_Model_tgtMajor out c).ds) =
                  SOME w /\
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L
                     (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC p (CL_tgtRs out) psi c))
                     sigma ==>
                   CL_Semantics_WellDenoted L sigma w)))))
Proof
  rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn h =>
    qspecl_then [`FF`, `env1`, `envC`, `p`, `nestedBit`, `pos`, `block`, `out`, `R`]
      mp_tac (MATCH_MP CL_Model_genRun_binders h)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `mpC` mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`psi`, `c`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qabbrev_tac `m = CL_BlockShape_majorIdxAt p c` >>
  qabbrev_tac `pref = CL_BlockShape_rulePrefixAt p c` >>
  qabbrev_tac `hd = CL_Expr_const (CL_Model_tgtMajor out c).ind (CL_Model_tgtMajor out c).lvls` >>
  qabbrev_tac `inst = CL_Expr_mkAppN hd (CL_Model_tgtMajor out c).ds` >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_THM] >>
  `LENGTH fvs = m + 1` by
    (qpat_assum `CL_openPisAtFvars (m + 1) _ 0 = SOME (fvs,oo)`
      (ACCEPT_TAC o MATCH_MP CL_Verify_openPisAtFvars_length)) >>
  qabbrev_tac `maj = EL m fvs` >>
  `oEL m fvs = SOME maj` by simp [oEL_THM, Abbr `maj`] >>
  `CL_Expr_ErasedEq (CL_Expr_fvarTypeD maj) (CL_Expr_mkAppN hd ((CL_Model_tgtMajor out c).ds ++ ifs))` by
    (qpat_assum `!i x nd. oEL i fvs = SOME x ==> _`
       (qspecl_then [`m`, `maj`, `CL_Expr_mkAppN hd ((CL_Model_tgtMajor out c).ds ++ ifs)`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >-
       (qpat_assum `m = pref + _` (fn hm =>
        qpat_assum `pref = LENGTH _` (fn hp =>
        qpat_assum `LENGTH ifs = _` (fn hi =>
          PURE_REWRITE_TAC [hm,hp,GSYM hi]))) >>
        simp_tac (srw_ss()) [oEL_THM, EL_APPEND_EQN]) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `CL_Expr_ErasedEq (CL_Expr_fvarTypeD maj) _`
    (mp_tac o REWRITE_RULE [CL_Model_mkAppN_append']) >>
  qpat_assum `Abbrev (inst = _)`
    (PURE_ONCE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  disch_then (strip_assume_tac o MATCH_MP (SPEC_ALL CL_Model_erasedEq_mkAppN_inv)) >>
  `CL_Expr_WScoped 0 (FST (EL c (CL_tgtRs out))).type` by
    metis_tac [CL_Model_recStage_tyClosed] >>
  `CL_Expr_WScoped m (CL_Expr_fvarTypeD maj)` by
    (qpat_assum `CL_openPisAtFvars (m + 1) _ 0 = SOME (fvs,oo)`
      (mp_tac o MATCH_MP CL_openPisAtFvars_typeWScoped) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`m`, `maj`] mp_tac) >> simp []) >>
  `CL_Expr_WScoped pref inst` by
    (qunabbrev_tac `inst` >>
     qspecl_then [`pref`, `(CL_Model_tgtMajor out c).ds`, `hd`] mp_tac CL_Expr_WScoped_mkAppN >>
     impl_tac >- simp [Abbr `hd`, CL_Expr_WScoped_def] >>
     impl_tac >- metis_tac [CL_ScB_def, CL_Expr_WScoped_mono] >>
     disch_then ACCEPT_TAC) >>
  rename1 `CL_Expr_ErasedEq x inst` >>
  `CL_Expr_WScoped pref x` by
    metis_tac [CL_Model_WScoped_of_erasedEq, CL_Model_WScoped_mkAppN_head] >>
  `?w. CL_Verify_denote (FST mpC) envC psi pref x = SOME w /\
       !sigma. CL_Semantics_Sat L
         (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC p (CL_tgtRs out) psi c)) sigma ==>
         CL_Semantics_WellDenoted L sigma w` by
    (qpat_assum `CL_SetTheory L` (fn h =>
       qspecl_then [`FF`, `envC`, `p`, `CL_tgtRs out`, `mpC`] mp_tac
         (MATCH_MP CL_Model_storedMajorSub_graded h)) >>
     impl_tac >- simp [] >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`c`, `EL c (CL_tgtRs out)`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`psi`, `fvs`, `oo`, `maj`] mp_tac) >>
     impl_tac >- (qpat_assum `Abbrev (m = _)` (PURE_ONCE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> first_assum ACCEPT_TAC) >>
     impl_tac >- (qpat_assum `Abbrev (m = _)` (PURE_ONCE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `x` mp_tac) >>
     impl_tac >- metis_tac [] >>
     qpat_assum `Abbrev (pref = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     impl_tac >- metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped] >>
     simp []) >>
  metis_tac [CL_Verify_denote_erasedEq]
QED
