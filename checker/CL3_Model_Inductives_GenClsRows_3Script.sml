Theory CL3_Model_Inductives_GenClsRows_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT3_Kernel_Inductives_RecCheck
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape
  CLT_Model_Currency CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenClsRows_1 CL3_Model_Inductives_GenClsRows_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun with_set_theory th args =
  first_assum (fn h => mp_tac (Q.SPECL args (MATCH_MP th h)));

Theorem frameV_append[local]:
  !L. CL_SetTheory L ==> !pds fds.
    (!l sigma ys. l < LENGTH pds ==>
       CL_Semantics_SpineFit L sigma (TAKE l pds) ys ==>
       CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
         (CL_List_getD pds l CL_Term_instInhabitedTerm)) /\
    (?bs b. LENGTH fds <= LENGTH bs /\ TAKE (LENGTH fds) bs = fds /\
       !sigma xs. CL_Semantics_SpineFit L sigma pds xs ==>
         CL_Semantics_WellDenoted L (CL_Semantics_consList xs sigma)
           (CL_Semantics_mkPisAV bs b)) ==>
    !l. l < LENGTH (pds ++ fds) ==> !sigma ys.
      CL_Semantics_SpineFit L sigma (TAKE l (pds ++ fds)) ys ==>
      CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
        (CL_List_getD (pds ++ fds) l CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >> Cases_on `l < LENGTH pds`
  >- (`l - LENGTH pds = 0` by decide_tac >>
      `l < LENGTH pds + LENGTH fds` by decide_tac >>
      `TAKE l (pds ++ fds) = TAKE l pds` by
        (qpat_x_assum `l - LENGTH pds = 0`
          (fn th => ONCE_REWRITE_TAC [TAKE_APPEND] >>
            ONCE_REWRITE_TAC [th] >> simp [])) >>
      `CL_List_getD (pds ++ fds) l CL_Term_instInhabitedTerm =
       CL_List_getD pds l CL_Term_instInhabitedTerm` by
        simp [CL_List_getD_def, oEL_THM, EL_APPEND] >>
      `CL_Semantics_SpineFit L sigma (TAKE l pds) ys` by
        (qpat_x_assum `TAKE l (pds ++ fds) = TAKE l pds`
          (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
      asm_rewrite_tac [] >>
      qpat_x_assum `!l sigma ys. l < LENGTH pds ==> _`
        (qspecl_then [`l`, `sigma`, `ys`] mp_tac) >> simp []) >>
  qabbrev_tac `k = l - LENGTH pds` >>
  `k < LENGTH fds` by (fs [Abbr`k`] >> decide_tac) >>
  `k < LENGTH bs` by decide_tac >>
  `k <= LENGTH fds` by decide_tac >>
  `TAKE l pds = pds` by (simp [TAKE_LENGTH_ID_rwt2] >> decide_tac) >>
  `TAKE l (pds ++ fds) = pds ++ TAKE k fds` by
    (qpat_x_assum `TAKE l pds = pds`
      (fn th => ONCE_REWRITE_TAC [TAKE_APPEND] >>
        ONCE_REWRITE_TAC [th] >> simp [Abbr`k`])) >>
  `CL_Semantics_SpineFit L sigma (pds ++ TAKE k fds) ys` by
    (qpat_x_assum `TAKE l (pds ++ fds) = pds ++ TAKE k fds`
      (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  with_set_theory CL_Semantics_spineFit_append_inv [`pds`, `TAKE k fds`, `sigma`, `ys`] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `xs` (qx_choose_then `zs` strip_assume_tac)) >>
  `TAKE k bs = TAKE k fds` by
    (qpat_x_assum `TAKE (LENGTH fds) bs = fds` (ONCE_REWRITE_TAC o single o SYM) >>
     simp [TAKE_TAKE]) >>
  `CL_List_getD bs k CL_Term_instInhabitedTerm =
   CL_List_getD fds k CL_Term_instInhabitedTerm` by
    (simp [CL_List_getD_def, oEL_THM] >>
     qpat_x_assum `TAKE (LENGTH fds) bs = fds` (ONCE_REWRITE_TAC o single o SYM) >>
     simp [EL_TAKE]) >>
  `CL_List_getD (pds ++ fds) l CL_Term_instInhabitedTerm =
   CL_List_getD fds k CL_Term_instInhabitedTerm` by
    (simp [CL_List_getD_def, oEL_THM, EL_APPEND] >> fs [Abbr`k`]) >>
  asm_rewrite_tac [CL_Semantics_consList_append] >>
  with_set_theory CL_Model_wellDenoted_piDom_at [`b`, `bs`, `CL_Semantics_consList xs sigma`] >>
  impl_tac >-
    (qpat_x_assum `!sigma xs. CL_Semantics_SpineFit L sigma pds xs ==> _`
      (qspecl_then [`sigma`, `xs`] mp_tac) >> simp []) >>
  disch_then (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `zs` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.genCls_frameV  Model_Inductives_GenClsRows.lean:223 *)
Theorem CL_Model_genCls_frameV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
    CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
    (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
       (!(psi:CL_Name -> num) (c:num) (j:num).
          c < LENGTH (CL_tgtRs out) ==>
          j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
          (!(l:num).
             l < LENGTH ((CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ++ (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j)) ==>
             (!(sigma:num -> 'V) (ys:'V list).
                CL_Semantics_SpineFit L sigma (TAKE l ((CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ++ (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j))) ys ==>
                CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
                  (CL_List_getD ((CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ++ (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j)) l CL_Term_instInhabitedTerm))))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 3 disch_tac >>
  gen_tac >> ntac 2 disch_tac >> rpt gen_tac >> ntac 2 disch_tac >>
  first_assum (fn h => match_mp_tac (MATCH_MP frameV_append h)) >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_THM] >>
  conj_tac
  >- (with_set_theory CL_Model_blockRulePdomsAV_length [`envC`,`mpC`] >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`pp`,`CL_tgtRs out`,`FF`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then `psi` assume_tac) >>
      with_set_theory CL_Model_blockRulePdomsAV_graded
        [`envC`,`pp`,`CL_tgtRs out`,`FF`,`mpC`] >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then `psi` mp_tac) >> simp []) >>
  with_set_theory CL_Model_genMinorTower
    [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] >>
  ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `mpC` mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`psi`,`c`,`j`] mp_tac) >> simp []
QED
