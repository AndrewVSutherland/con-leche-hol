Theory CL3_Model_Inductives_GenClsSem_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env CLT_Term_Syntax
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Interp CL_Verify_Shift_1
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Level
  CL_Model_OpenedCtx_1 CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Shift CLT_Model_Currency CL_Verify_Subst_1 CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Reading_SubstFvars_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Model_Inductives_TargetOutIdx_1 CL3_Model_Inductives_TargetOutIdx_2 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_GenSynKit_1 CL3_Model_Inductives_GenSynKit_2
  CL3_Model_Inductives_GenSynKit_3 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genCls_index_entries[local]:
  !a env psi r n ifs tail dR.
    LENGTH ifs = n /\ LENGTH tail = n /\ LENGTH dR = r + n + 1 /\
    (!k x. oEL k ifs = SOME x ==>
      CL_Verify_denote a env psi (r + k) (CL_Expr_fvarTypeD x) =
      SOME (CL_List_getD dR (r + k) CL_Term_instInhabitedTerm)) /\
    (!k x. oEL k ifs = SOME x ==>
      ?q. oEL k tail = SOME q /\
        CL_Verify_denote a env psi (r + k) (CL_Expr_fvarTypeD x) = SOME q) ==>
    TAKE n (DROP r dR) = tail
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH (DROP r dR) = n + 1` by simp[LENGTH_DROP] >>
  simp[LIST_EQ_REWRITE, LENGTH_TAKE_EQ] >>
  rpt strip_tac >> rename1 `k < n` >>
  `oEL k ifs = SOME (EL k ifs)` by simp[oEL_THM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  first_x_assum (drule_then assume_tac) >>
  `r + k < LENGTH dR` by decide_tac >>
  gvs[oEL_EQ_EL, CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_TAKE, EL_DROP]
QED

Theorem genCls_fit_tail[local]:
  !L ab pars ids u w base frame av is.
    CL_SetTheory L /\ LENGTH ab = LENGTH (pars ++ ids) /\
    CL_Semantics_interp L base (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) =
    CL_Semantics_interp L base (CL_Semantics_mkPisAV (pars ++ ids) (CL_Term_Term_sort w)) /\
    CL_Semantics_SpineFit L base pars av /\
    CL_Semantics_SpineFit L (CL_Semantics_consList av base) ids is /\
    frame = CL_Semantics_consList av base ==>
    CL_Semantics_SpineFit L frame (DROP (LENGTH pars) ab) is
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`pars`,`av`,`ids`,`is`,`base`] (MATCH_MP CL_Semantics_SpineFit_append h)) >>
    mp_tac (Q.SPECL [`ab`,`pars ++ ids`,`base`,`base`,`u`,`w`]
      (MATCH_MP CL_Semantics_spineFit_iff_of_mkPisAV_eq h))) >>
  ntac 2 (impl_tac >- simp[]) >> disch_then (mp_tac o Q.SPEC `av ++ is`) >>
  simp[] >> rpt strip_tac >>
  `CL_Semantics_SpineFit L base (TAKE (LENGTH pars) ab ++ DROP (LENGTH pars) ab) (av ++ is)`
    by simp[TAKE_DROP] >>
  qpat_assum `CL_SetTheory L` (fn h => drule_then strip_assume_tac
    (MATCH_MP CL_Semantics_spineFit_append_inv h)) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    qpat_assum `CL_Semantics_SpineFit L base pars av`
      (mp_tac o MATCH_MP (MATCH_MP CL_Semantics_SpineFit_length_eq h)) >>
    qpat_assum `CL_Semantics_SpineFit L base (TAKE _ ab) _`
      (mp_tac o MATCH_MP (MATCH_MP CL_Semantics_SpineFit_length_eq h))) >>
  `LENGTH pars <= LENGTH ab` by simp[] >> simp[LENGTH_TAKE_EQ] >>
  rpt strip_tac >>
  `LENGTH av = LENGTH as1` by metis_tac[] >>
  gvs[APPEND_11_LENGTH]
QED

(* Lean: ConLeche.Model.genCls_coreII  Model_Inductives_GenClsSem.lean:469 *)
Theorem CL_Model_genCls_coreII:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos
            block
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
            (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos
               block
               out
               R) ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (!(cvI:CL_ConstantVal).
                CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out c cvI ==>
                (!(ty:CL_Expr).
                   CL_Model_FormerRead L envC mpC (CL_Model_tgtClsD d Dc out c)
                     (CL_Model_tgtClsM mc pp out c)
                     ty ==>
                   CL_List_getD
                     (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos block out R).formerTys
                     (CL_Model_genClsOf (FST (SND R)) c)
                     CL_instInhabitedExpr =
                     CL_Expr_instantiateLevelParams cvI.levelParams (CL_Model_tgtMajor out c).lvls ty ==>
                   pp.nP <= CL_BlockShape_rulePrefixAt pp c ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
                      LENGTH xs = CL_BlockShape_rulePrefixAt pp c ==>
                      (!(is:'V list).
                         CL_Semantics_Sat L
                           (REVERSE ((CL_Model_tgtClsD d Dc out c).params (CL_Model_tgtClspsi cvc out psi c)))
                           (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
                              (CL_Model_tgtRP pp c)
                              (CL_Semantics_consList xs rho)) ==>
                         CL_Semantics_SpineFit L
                           (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
                              (CL_Model_tgtRP pp c)
                              (CL_Semantics_consList xs rho))
                           ((CL_Model_tgtClsD d Dc out c).ids (CL_Model_tgtClsM mc pp out c)
                              (CL_Model_tgtClspsi cvc out psi c))
                           is ==>
                         CL_Semantics_SpineFit L (CL_Semantics_consList xs rho)
                           (TAKE (CL_Model_tgtMajor out c).nIdx
                              (DROP (CL_BlockShape_rulePrefixAt pp c)
                                 (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c)))
                           is)))))))
Proof
  rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`FF`,`env1`,`envC`,`pp`,`nestedBit`,`pos`,`block`,`out`,`R`]
      (MATCH_MP CL_Model_genRun_binders h))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPEC `mpC`) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.SPECL [`psi`,`c`]) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `CL_Model_tgtMajor out c = _` (K ALL_TAC) >>
  qpat_x_assum `CL_BlockShape_rulePrefixAt pp c = LENGTH _` (K ALL_TAC) >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerRead_def]) >>
  `CL_Model_tgtRP pp c = CL_BlockShape_rulePrefixAt pp c`
    by simp[CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  fs[] >>
  qabbrev_tac `r = CL_BlockShape_rulePrefixAt pp c` >>
  qabbrev_tac `maj = CL_Model_tgtMajor out c` >>
  qabbrev_tac `D = CL_Model_tgtClsD d Dc out c` >>
  qabbrev_tac `mm = CL_Model_tgtClsM mc pp out c` >>
  qabbrev_tac `psiC = CL_Level_substFn psi cvI.levelParams maj.lvls` >>
  qabbrev_tac `dsa = CL_Model_tgtOutDsa (FST mpC) envC pp out psi c` >>
  qabbrev_tac `sigma = CL_Semantics_consList xs rho` >>
  qabbrev_tac `dR = CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c` >>
  `CL_instPisWith maj.ds (CL_Expr_instantiateLevelParams cvI.levelParams maj.lvls ty) = SOME ty'` by (
    qpat_assum `CL_List_getD _ _ _ = CL_Expr_instantiateLevelParams _ _ _` (fn h =>
      qpat_assum `CL_instPisWith _ _ = SOME ty'` (ACCEPT_TAC o REWRITE_RULE [h]))) >>
  qpat_x_assum `!p. ?ab u. CL_Verify_denote _ _ p _ _ = _ /\ _`
    (strip_assume_tac o Q.SPEC `psiC`) >>
  `CL_Model_LfpClause L (FST mpC) D` by (
    qpat_assum `CL_Model_EnvModelM _ _ _ _`
      (mp_tac o last o CONJUNCTS o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
    disch_then (mp_tac o Q.SPEC `D`) >> simp[]) >>
  `LENGTH (D.params psiC) = LENGTH maj.ds /\ LENGTH (D.ids mm psiC) = maj.nIdx` by (
    qpat_assum `!p. CL_Model_tgtClspsi _ _ p _ = _` (fn h =>
      qpat_assum `!p. LENGTH (D.params _) = _` (mp_tac o REWRITE_RULE [Q.SPEC `psi` h] o Q.SPEC `psi`) >>
      qpat_assum `!p. LENGTH (D.ids mm _) = _` (mp_tac o REWRITE_RULE [Q.SPEC `psi` h] o Q.SPEC `psi`)) >>
    simp[Abbr `psiC`]) >>
  `LENGTH (D.pars mm psiC) = LENGTH maj.ds /\
   CL_Semantics_Sat L (REVERSE (D.pars mm psiC)) (CL_Model_keyFrame L dsa r sigma)` by (
    qpat_assum `CL_Model_LfpClause _ _ _` (fn h =>
      let val facts = CONJUNCTS (REWRITE_RULE [CL_Model_LfpClause_def] h)
      in assume_tac (List.nth (facts,9)) >> assume_tac (List.nth (facts,10)) end) >>
    simp[]) >>
  `LENGTH ab = LENGTH maj.ds + maj.nIdx` by decide_tac >>
  `IS_SOME (CL_Expr_stripPis (LENGTH maj.ds) ty)` by (
    `CL_Model_TailOk ty` by (
      qpat_assum `CL_Verify_denote _ _ psiC 0 ty = SOME _` (fn h =>
        POP_ASSUM_LIST (K ALL_TAC) >> assume_tac h >> metis_tac[CL_Model_tailOk_of_read])) >>
    mp_tac (Q.SPECL [`(cvI:CL_ConstantVal).levelParams`,`(maj:CL_TargetMajor).lvls`,`ty`] CL_Model_tail_instantiateLevelParams) >>
    strip_tac >>
    mp_tac (Q.SPECL [`(maj:CL_TargetMajor).ds`,`CL_Expr_instantiateLevelParams (cvI:CL_ConstantVal).levelParams (maj:CL_TargetMajor).lvls ty`,`ty'`]
      CL_Model_tail_instPisWith) >>
    impl_tac >- simp[] >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    irule CL_Model_stripPis_isSome_of_piCount >> decide_tac) >>
  `!x. MEM x maj.ds ==> CL_Expr_WScoped r x /\ CL_Expr_looseBVarsBounded 0 x` by
    (qpat_assum `!x. MEM x maj.ds ==> CL_Expr_WScoped pp.nP x /\ _` (fn hs =>
      qpat_assum `pp.nP <= r` (fn hn =>
        POP_ASSUM_LIST (K ALL_TAC) >>
        map_every assume_tac [hs,hn] >> metis_tac[CL_Expr_WScoped_mono]))) >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi r maj.ds dsa` by (
    qpat_assum `!p. CL_Verify_DenoteSpine _ _ p _ _ _` (mp_tac o Q.SPEC `psi`) >> simp[Abbr `dsa`]) >>
  qabbrev_tac `tau = CL_Model_substTau (LENGTH maj.ds) r (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm)` >>
  qabbrev_tac `tail = CL_Term_Term_substTele tau 0 (DROP (LENGTH maj.ds) ab)` >>
  `CL_Verify_denote (FST mpC) envC psi r ty' = SOME (CL_Semantics_mkPisAV tail (CL_Term_Term_sort u))` by (
    qpat_assum `CL_SetTheory L` (fn h =>
      mp_tac (Q.SPECL [`envC`,`psi`,`mpC`] (MATCH_MP CL_Model_instTele_read h))) >>
    impl_tac >- simp[] >> disch_then (mp_tac o Q.SPEC `ty`) >>
    impl_tac >- simp[] >>
    disch_then (mp_tac o Q.SPECL [`(cvI:CL_ConstantVal).levelParams`,`r`,`(maj:CL_TargetMajor).lvls`,`(maj:CL_TargetMajor).ds`]) >>
    impl_tac >- simp[] >> disch_then (mp_tac o Q.SPECL [`dsa`]) >>
    impl_tac >- simp[] >> disch_then (mp_tac o Q.SPECL [`ab`,`u`]) >>
    impl_tac >- (
      qpat_assum `Abbrev (psiC = _)` (fn h =>
        simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] h)])) >>
    simp[] >> disch_then (mp_tac o Q.SPEC `ty'`) >>
    simp[Abbr `tail`, Abbr `tau`]) >>
  `LENGTH tail = maj.nIdx` by simp[Abbr `tail`, CL_Model_substTele_length, LENGTH_DROP] >>
  mp_tac (Q.SPECL [`FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,`envC`,`psi`,`(maj:CL_TargetMajor).nIdx`,`r`,`ty'`,`ifs`,`body`,
     `CL_Semantics_mkPisAV tail (CL_Term_Term_sort u)`] CL_Model_denote_openPis) >>
  simp[] >> strip_tac >>
  `CL_Semantics_stripPisAV maj.nIdx (CL_Semantics_mkPisAV tail (CL_Term_Term_sort u)) =
    SOME (tail, CL_Semantics_mkPisAV (DROP maj.nIdx tail) (CL_Term_Term_sort u))` by
    (mp_tac (Q.SPECL [`(maj:CL_TargetMajor).nIdx`,`tail`,`CL_Term_Term_sort u`]
       CL_Model_stripPisAV_mkPisAV_take) >> simp[]) >>
  qpat_assum `CL_Semantics_stripPisAV _ _ = SOME (tail,_)` (fn h =>
    qpat_x_assum `CL_Semantics_stripPisAV _ _ = SOME (pps,b)`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [h])) >>
  qpat_x_assum `tail = pps` (SUBST_ALL_TAC o SYM) >>
  `TAKE maj.nIdx (DROP r dR) = tail` by (
    mp_tac (Q.SPECL [`FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,
      `envC`,`psi`,`r`,`(maj:CL_TargetMajor).nIdx`,`ifs`,`tail`,`dR`] genCls_index_entries) >>
    simp[]) >>
  `LENGTH dsa = LENGTH maj.ds` by metis_tac[CL_Model_DenoteSpine_length_eq] >>
  `CL_Model_keyFrame L dsa r sigma = CL_Semantics_substE L tau 0 sigma` by (
    simp[Abbr `tau`] >> metis_tac[CL_Model_keyFrame_eq_substE]) >>
  simp[Abbr `tail`, CL_Semantics_spineFit_substTele] >>
  qabbrev_tac `base = \j. sigma (j + r)` >>
  qabbrev_tac `av = MAP (CL_Semantics_interp L sigma) dsa` >>
  `CL_Model_keyFrame L dsa r sigma = CL_Semantics_consList av base` by
    (qpat_assum `Abbrev (base = _)` (fn hb =>
      qpat_assum `Abbrev (av = _)` (fn ha =>
        REWRITE_TAC (CL_Model_keyFrame_def :: map (REWRITE_RULE [markerTheory.Abbrev_def]) [ha,hb])))) >>
  `CL_Semantics_SpineFit L base (D.pars mm psiC) av` by (
    qpat_assum `CL_SetTheory L` (fn h => irule (MATCH_MP CL_Model_spineFit_of_sat_consList h)) >>
    conj_tac >- simp[Abbr `av`] >> metis_tac[]) >>
  `CL_Semantics_SpineFit L (CL_Semantics_substE L tau 0 sigma) (DROP (LENGTH (D.pars mm psiC)) ab) is` by (
    irule genCls_fit_tail >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qexistsl_tac [`av`,`base`,`D.ids mm psiC`,`u`,`D.w psiC`] >> simp[] >> metis_tac[]) >>
  qpat_assum `LENGTH (D.pars mm psiC) = LENGTH maj.ds` (fn h =>
    qpat_assum `CL_Semantics_SpineFit L _ (DROP (LENGTH (D.pars mm psiC)) ab) is`
      (ACCEPT_TAC o REWRITE_RULE [h]))
QED
