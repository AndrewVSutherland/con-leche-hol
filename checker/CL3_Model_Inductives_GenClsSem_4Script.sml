Theory CL3_Model_Inductives_GenClsSem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_Verify_Shift CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote_Lemmas CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_GenRec CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CL_Verify_Shift_1 CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CL_Kernel_ExprOps_1 CL_Verify_Denote_IndFrame_1 CLT_Model_Currency CL_Verify_Subst_1 CLT_Verify_Denote
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
  CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
  CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenClsRd  Model_Inductives_GenClsSem.lean:302 *)
Definition CL_Model_GenClsRd_def:
  CL_Model_GenClsRd (L:'V CL_SetTheory_ops) (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (pp:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (c:num)
    (cvI:CL_ConstantVal) <=>
    (?(caps:CL_IndCaps).
       CL_Env_findQ envC (CL_Model_tgtMajor out c).ind = SOME (CL_ConstantInfo_indInfo cvI caps)) /\
    CL_Model_LfpDatum_member (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtClsM mc pp out c) =
      (CL_Model_tgtMajor out c).ind /\
    MEM (CL_Model_tgtClsD d Dc out c) (SND mpC) /\
    CL_Model_tgtClsM mc pp out c < (CL_Model_tgtClsD d Dc out c).k /\
    ALL_DISTINCT (CL_Model_tgtClsD d Dc out c).names /\
    LENGTH (CL_Model_tgtClsD d Dc out c).names = (CL_Model_tgtClsD d Dc out c).k /\
    ALL_DISTINCT cvI.levelParams /\
    LENGTH (CL_Model_tgtMajor out c).lvls = LENGTH cvI.levelParams /\
    (!(psi:CL_Name -> num).
       CL_Model_tgtClspsi cvc out psi c =
         CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) /\
    (!(x:CL_Expr).
       MEM x (CL_Model_tgtMajor out c).ds ==> CL_Expr_WScoped pp.nP x /\ CL_Expr_looseBVarsBounded 0 x) /\
    (!(psi:CL_Name -> num).
       LENGTH ((CL_Model_tgtClsD d Dc out c).params (CL_Model_tgtClspsi cvc out psi c)) =
         LENGTH (CL_Model_tgtMajor out c).ds) /\
    (!(psi:CL_Name -> num).
       LENGTH
         ((CL_Model_tgtClsD d Dc out c).ids (CL_Model_tgtClsM mc pp out c) (CL_Model_tgtClspsi cvc out psi c)) =
         (CL_Model_tgtMajor out c).nIdx) /\
    CL_Model_tgtClsNIdx d pp out c = (CL_Model_tgtMajor out c).nIdx /\
    (!(psi:CL_Name -> num).
       CL_Verify_DenoteSpine (FST mpC) envC psi (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds
         (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
       CL_Model_tgtClsG L d (FST mpC) envC pp out psi rho xs c <=>
         CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
       LENGTH xs = CL_Model_tgtRP pp c ==>
       CL_Model_tgtClsFr L d (FST mpC) envC pp out psi rho xs c =
         CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
           (CL_Semantics_consList xs rho)) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
       CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
       CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC pp out psi rho xs c ==>
       CL_Semantics_Sat L
         (REVERSE ((CL_Model_tgtClsD d Dc out c).params (CL_Model_tgtClspsi cvc out psi c)))
         (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
            (CL_Semantics_consList xs rho))) /\
    (!(j:num) (ctor:CL_ConstantVal # num).
       oEL j (CL_Model_tgtMajor out c).ctors = SOME ctor ==>
       j < (CL_Model_tgtClsD d Dc out c).nctors (CL_Model_tgtClsM mc pp out c) /\
       (?(iT:CL_Name).
          CL_Env_findQ envC ((CL_Model_tgtClsD d Dc out c).ctorName (CL_Model_tgtClsM mc pp out c) j) =
            SOME (CL_ConstantInfo_ctorInfo (FST ctor) (LENGTH (CL_Model_tgtMajor out c).ds) (SND ctor) iT)) /\
       (FST ctor).levelParams = cvI.levelParams /\
       (!(mm:num).
          mm < (CL_Model_tgtClsD d Dc out c).k ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ envC (CL_Model_LfpDatum_member (CL_Model_tgtClsD d Dc out c) mm) =
               SOME (CL_ConstantInfo_indInfo cv caps) /\
             cv.levelParams = cvI.levelParams))) /\
    (!(cv:CL_ConstantVal).
       cv.levelParams = cvI.levelParams ==>
       CL_targetCtorAt (CL_Model_tgtMajor out c) cv =
         CL_Expr_instantiateLevelParams cv.levelParams (CL_Model_tgtMajor out c).lvls cv.type) /\
    (CL_Model_tgtMajor out c).nPc = LENGTH (CL_Model_tgtMajor out c).ds
End

fun from_set th k = first_assum (fn a => k (MATCH_MP th a));

(* Lean: ConLeche.Model.genCls_coreI  Model_Inductives_GenClsSem.lean:364 *)
Theorem CL_Model_genCls_coreI:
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
                pp.nP <= CL_BlockShape_rulePrefixAt pp c ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
                   LENGTH xs = CL_BlockShape_rulePrefixAt pp c ==>
                   CL_Semantics_SpineFit L rho
                     (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c)
                     xs ==>
                   (!(is:'V list).
                      CL_Semantics_SpineFit L (CL_Semantics_consList xs rho)
                        (TAKE (CL_Model_tgtMajor out c).nIdx
                           (DROP (CL_BlockShape_rulePrefixAt pp c)
                              (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c)))
                        is ==>
                      CL_Semantics_Sat L
                        (REVERSE ((CL_Model_tgtClsD d Dc out c).params (CL_Model_tgtClspsi cvc out psi c)))
                        (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
                           (CL_Model_tgtRP pp c)
                           (CL_Semantics_consList xs rho)) /\
                      CL_Semantics_SpineFit L
                        (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
                           (CL_Model_tgtRP pp c)
                           (CL_Semantics_consList xs rho))
                        ((CL_Model_tgtClsD d Dc out c).ids (CL_Model_tgtClsM mc pp out c)
                           (CL_Model_tgtClspsi cvc out psi c))
                        is /\
                      CL_Semantics_interp L (CL_Semantics_consList (xs ++ is) rho)
                        (CL_List_getD (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c)
                           (CL_BlockShape_rulePrefixAt pp c + (CL_Model_tgtMajor out c).nIdx)
                           CL_Term_instInhabitedTerm) =
                        CL_SetTheory_app L
                          (CL_Model_LfpDatum_carrier L (CL_Model_tgtClsD d Dc out c)
                             (CL_Model_tgtClspsi cvc out psi c)
                             (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
                                (CL_Model_tgtRP pp c)
                                (CL_Semantics_consList xs rho))
                             (CL_Model_tgtClsM mc pp out c))
                          (CL_Semantics_tupW L
                             ((CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc pp out c)
                                (CL_Model_tgtClspsi cvc out psi c))
                             is)))))))
Proof
  rpt (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  from_set CL_Model_genRun_binders
    (qspecl_then [`FF`,`env1`,`envC`,`pp`,`nestedBit`,`pos`,`block`,`out`,`R`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `mpC` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`psi`,`c`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`cls`,`ty`,`ifs`,`body`] strip_assume_tac) >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_EQ_EL] >>
  from_set CL_Model_recStage_tyPis (qspecl_then [`envC`,`mpC`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`pp`,`CL_tgtRs out`,`FF`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  qpat_x_assum `!p. CL_Model_tgtClspsi _ _ p _ = _` (qspec_then `psi` assume_tac) >>
  qpat_x_assum `!p. LENGTH ((_ : 'V CL_Model_LfpDatum).params (CL_Model_tgtClspsi _ _ p _)) = _`
    (qspec_then `psi` assume_tac) >>
  qpat_x_assum `!p. LENGTH ((_ : 'V CL_Model_LfpDatum).ids _ (CL_Model_tgtClspsi _ _ p _)) = _`
    (qspec_then `psi` assume_tac) >>
  qpat_x_assum `!p. CL_Verify_DenoteSpine _ _ p _ _ _` (qspec_then `psi` assume_tac) >>
  `CL_Model_tgtRP pp c = CL_BlockShape_rulePrefixAt pp c` by
    REWRITE_TAC [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  qpat_x_assum `CL_Model_tgtRP pp c = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [CL_Model_blockRulePdomsAV_def]) >>
  qabbrev_tac `rP = CL_BlockShape_rulePrefixAt pp c` >>
  qabbrev_tac `nI = (CL_Model_tgtMajor out c).nIdx` >>
  qabbrev_tac `dR = CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c` >>
  qabbrev_tac `dC = CL_Model_blockRecConclAV (FST mpC) envC pp (CL_tgtRs out) psi c` >>
  qabbrev_tac `D = CL_Model_tgtClsD d Dc out c` >>
  qabbrev_tac `mm = CL_Model_tgtClsM mc pp out c` >>
  qabbrev_tac `dsa = CL_Model_tgtOutDsa (FST mpC) envC pp out psi c` >>
  qabbrev_tac `ds = (CL_Model_tgtMajor out c).ds` >>
  qabbrev_tac `us = (CL_Model_tgtMajor out c).lvls` >>
  `nI <= LENGTH (DROP rP dR)` by (simp [LENGTH_DROP] >> decide_tac) >>
  `LENGTH is = nI` by (
    from_set CL_Semantics_SpineFit_length_eq
      (qspecl_then [`TAKE nI (DROP rP dR)`,`CL_Semantics_consList xs rho`,`is`] mp_tac) >>
    simp [LENGTH_TAKE]) >>
  `CL_Semantics_SpineFit L rho (TAKE (rP + nI) dR) (xs ++ is)` by (
    ONCE_REWRITE_TAC [TAKE_SUM] >>
    irule CL_Semantics_SpineFit_append >> simp []) >>
  `!rho'. CL_Semantics_WellDenoted L rho' (CL_Semantics_mkPisAV dR dC)` by metis_tac [] >>
  `CL_Model_WellDenotedTy L (CL_Semantics_consList (xs ++ is) rho)
     (CL_List_getD dR (rP + nI) CL_Term_instInhabitedTerm)` by (
    from_set CL_Model_prefixDoms_graded_of_tower (qspecl_then [`dR`,`dC`,`LENGTH dR`] mp_tac) >>
    REWRITE_TAC [LESS_EQ_REFL, TAKE_LENGTH_ID] >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `rP + nI` mp_tac) >>
    impl_tac >- simp [] >>
    disch_then (qspecl_then [`rho`,`xs ++ is`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> DISCH_THEN ACCEPT_TAC) >>
  qabbrev_tac `wa = CL_List_getD dR (rP + nI) CL_Term_instInhabitedTerm` >>
  `CL_Env_findQ envC (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cvI caps)` by metis_tac [] >>
  `CL_Verify_denote (FST mpC) envC psi (rP + nI)
      (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ ifs)) = SOME wa` by metis_tac [] >>
  `!x. MEM x ds ==> CL_Expr_WScoped rP x` by metis_tac [CL_Expr_WScoped_mono] >>
  from_set CL_Model_keyLeaf (qspecl_then [`envC`,`psi`,`mpC`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `D` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `mm` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cvI`,`caps`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`us`,`rP + nI`,`rP`] mp_tac) >> impl_tac >- decide_tac >>
  disch_then (qspecl_then [`ds`,`ifs`,`wa`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- metis_tac [] >> impl_tac >- metis_tac [] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `dsa` mp_tac) >> impl_tac >- metis_tac [] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) (qx_choose_then `isa` strip_assume_tac)) >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi (rP + nI) ifs
     (MAP (\k. CL_Term_Term_bvar (rP + nI - 1 - (rP + k))) (COUNT_LIST (LENGTH ifs)))` by (
    irule CL_Model_denoteSpine_fvars >> metis_tac [CL_openPisAtFvars_index]) >>
  `isa = MAP (\k. CL_Term_Term_bvar (rP + nI - 1 - (rP + k))) (COUNT_LIST nI)` by
    metis_tac [CL_Model_DenoteSpine_unique] >>
  `MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ is) rho)) isa = is` by
    metis_tac [CL_Model_map_fieldBvars] >>
  `CL_Model_dropV (rP + nI - rP) (CL_Semantics_consList (xs ++ is) rho) =
     CL_Semantics_consList xs rho` by (
    `rP + nI - rP = LENGTH is` by simp [] >>
    qpat_x_assum `rP + nI - rP = LENGTH is` (fn h =>
      REWRITE_TAC [h, FUN_EQ_THM, CL_Model_dropV_def, CL_Semantics_consList_append,
                   CL_Semantics_consList_apply_add])) >>
  qpat_x_assum `!rr. CL_Model_WellDenotedTy _ rr wa ==> _`
    (qspec_then `CL_Semantics_consList (xs ++ is) rho` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  `CL_Model_tgtClspsi cvc out psi c = CL_Level_substFn psi cvI.levelParams us` by metis_tac [] >>
  fs []
QED
