Theory CL3_Model_Inductives_GenRecFit2_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Verify_Denote CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Inductives_GenRecPre_1 CL3_Model_Inductives_GenRecPre_2
  CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4 CL3_Model_Inductives_GenRecPre_5
  CL3_Model_Inductives_GenRecPre_6 CL3_Model_Inductives_GenRecPre_7 CL3_Model_Inductives_GenRecPre_8
  CL3_Model_Inductives_GenRecPre_9 CL3_Model_Inductives_GenRecPre_10 CL3_Model_Inductives_GenRecPre_11
  CL3_Model_Inductives_GenRecPre_12 CL3_Model_Inductives_GenRecPre_13 CL3_Model_Inductives_GenRecPre_14
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_GenRecFitBase_1 CL3_Model_Inductives_GenRecFitBase_2
  CL3_Model_Inductives_GenRecFitBase_3 CL3_Verify_Denote_ConstsBound_1 CL3_Model_Inductives_BlockAssembly_7
  CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_GenRecFit2_1 CL3_Model_Inductives_GenRecFit2_2
  CL3_Model_Inductives_TargetOutRow_1 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_8 CL3_Verify_Inductives_GenRecRun_1 CL3_Model_Inductives_NestPosMono_3 CL3_Verify_Inductives_RecCheckRun_1 CL3_Model_Inductives_BlockDatum_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRecFit2  Model_Inductives_GenRecFit2.lean:265 *)
Theorem CL_Model_genRecFit2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          !(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
            CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
            CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
            CL_Model_LfpCover L envC (SND mpC) [] ==>
            (!(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list).
               d = CL_Model_blockDataOf L pp pk uOfD ppsOf ==>
               (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_GenClsBack L envC pp out mpC d Dc mc cvc psi rho) ==>
               (!(c:num). c < LENGTH (CL_tgtRs out) ==>
                  pp.nP <= CL_BlockShape_rulePrefixAt pp c /\
                  ?(cvI:CL_ConstantVal). CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out c cvI) ==>
               (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                  oEL j (CL_tgtRs out) = SOME r ==>
                  (!(i:num) (ctor:CL_ConstantVal # num).
                     oEL i (SND (SND (SND r))) = SOME ctor ==>
                     ?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT) /\
                       CL_Verify_ConstsBound envC (FST ctor).type /\
                       (!(psi:CL_Name -> num).
                          CL_Verify_denote (FST mpC) envC psi 0 (FST ctor).type =
                            SOME (CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psi)))) ==>
               (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                  oEL j (CL_tgtRs out) = SOME r ==>
                  (!(i:num) (ctor:CL_ConstantVal # num).
                     oEL i (SND (SND (SND r))) = SOME ctor ==>
                     CL_Model_GenFit2 L envC mpC pp out j i ctor)))))
Proof
  rpt strip_tac
  >> ‘j < LENGTH (CL_tgtRs out)’ by fs [oEL_EQ_EL]
  >> qpat_x_assum ‘!c. c < LENGTH (CL_tgtRs out) ==> _’
       (qspec_then ‘j’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> ‘oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor’ by
       (drule_then (SUBST1_TAC o SYM) CL_Model_tgtRs_ctors >> first_assum ACCEPT_TAC)
  >> qpat_x_assum ‘!j r. oEL j (CL_tgtRs out) = SOME r ==> _’
       (qspecl_then [‘j’,‘r’] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [‘i’,‘ctor’] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> REWRITE_TAC [CL_Model_GenFit2_def]
  >> rpt strip_tac
  >> fs [CL_Model_GenPs_def, CL_Model_GenLv_def]
  >> ‘!q. MEM q (FST ctor).levelParams ==>
         psij q = CL_Model_tgtClspsi cvc out psi j q’ by
       (Cases_on ‘(CL_Model_tgtMajor out j).member’
        >- (qpat_x_assum ‘CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _’
              (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def])
            >> qpat_x_assum ‘!ii cc. oEL ii (CL_Model_tgtMajor out j).ctors = SOME cc ==> _’
                 (qspecl_then [‘i’,‘ctor’] mp_tac)
            >> simp [] >> strip_tac
            >> qpat_x_assum ‘!ppsi. CL_Model_tgtClspsi cvc out ppsi j = _’
                 (qspec_then ‘psi’ SUBST1_TAC)
            >> fs [])
        >> fs [CL_Model_tgtClspsi_def])
  >> ‘CL_Model_tgtClsFr L d (FST mpC) envC pp out psi rho
         (MAP (CL_Semantics_interp L rho) xs) j =
      CL_Semantics_consList (MAP (CL_Semantics_interp L rho) ps) rho’ by
       (Cases_on ‘(CL_Model_tgtMajor out j).member’
        >- (qpat_x_assum ‘CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _’
              (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def])
            >> ‘LENGTH (CL_Model_tgtOutDsa (FST mpC) envC pp out psi j) =
                 (CL_Model_tgtMajor out j).nPc’ by
                 (qpat_x_assum ‘!ppsi. CL_Verify_DenoteSpine _ _ ppsi _ _ _’
                    (qspec_then ‘psi’ (mp_tac o MATCH_MP CL_Model_DenoteSpine_length_eq))
                  >> simp [])
            >> ‘(\k. CL_Semantics_consList (MAP (CL_Semantics_interp L rho) xs)
                       rho (k + CL_Model_tgtRP pp j)) = rho’ by
                 (‘LENGTH (MAP (CL_Semantics_interp L rho) xs) = CL_Model_tgtRP pp j’ by
                    simp [CL_Model_tgtRP_def, GSYM CL_BlockShape_rulePrefixAt_def]
                  >> qpat_x_assum ‘LENGTH (MAP _ xs) = _’ (SUBST1_TAC o SYM)
                  >> simp [FUN_EQ_THM, CL_Semantics_consList_apply_add])
            >> simp [CL_Model_tgtClsFr_def, CL_Model_keyFrame_def]
            >> ‘MAP (CL_Semantics_interp L
                       (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) xs) rho))
                     (CL_Model_tgtOutDsa (FST mpC) envC pp out psi j) =
                MAP (CL_Semantics_interp L rho) ps’ suffices_by simp []
            >> simp [LIST_EQ_REWRITE, EL_MAP]
            >> rpt strip_tac
            >> qpat_x_assum ‘!q. q < (CL_Model_tgtMajor out j).nPc ==> _’
                 (qspec_then ‘x’ mp_tac)
            >> fs [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM])
        >> ‘(CL_Model_tgtMajor out j).nPc = pp.nP’ by
             (mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
                        CL_Model_genRun_at)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> disch_then (qspec_then ‘j’ mp_tac)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> strip_tac
              >> mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
                           CL_Model_genRun_cls_lt)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> disch_then (qspec_then ‘j’ mp_tac)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> simp [] >> strip_tac
              >> mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
                           CL_Model_genRun_class)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> disch_then (qspec_then ‘cls’ mp_tac)
              >> impl_tac >- first_assum ACCEPT_TAC
              >> strip_tac
              >> fs [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, CL_ClassMajorRun_def]
              >> drule CL_targetMajorOf_run
              >> strip_tac
              >> drule CL_TargetMajorRun_member_facts
              >> disch_then (qspec_then ‘x’ mp_tac)
              >> simp [])
        >> ‘d.nP = pp.nP’ by
             (simp [CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def,
                   CL_Model_blockDataPre_def])
        >> ‘pp.nP <= LENGTH xs’ by simp []
        >> simp [CL_Model_tgtClsFr_def]
        >> ‘TAKE pp.nP (MAP (CL_Semantics_interp L rho) xs) =
            MAP (CL_Semantics_interp L rho) ps’ suffices_by simp []
        >> simp [LIST_EQ_REWRITE, EL_TAKE, EL_MAP]
        >> qx_gen_tac ‘q’ >> strip_tac
        >> qpat_x_assum ‘!q. q < (CL_Model_tgtMajor out j).nPc ==> _’
             (qspec_then ‘q’ mp_tac)
        >> ‘q < LENGTH xs’ by decide_tac
        >> fs [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM, EL_TAKE, EL_MAP])
  >> qspec_then ‘L’ mp_tac CL_Model_genFit2_core
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [‘FF’,‘envC’,‘pp’,‘out’,‘mpC’] mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [‘d’,‘Dc’,‘mc’,‘cvc’] mp_tac)
  >> impl_tac >- simp []
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [‘psi’,‘rho’] mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [‘j’,‘r’] mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspec_then ‘cvI’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [‘i’,‘ctor’] mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspec_then ‘psij’ mp_tac)
  >> impl_tac >- simp []
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [‘xs’,‘ps’,‘mid’] mp_tac)
  >> impl_tac >- simp []
  >> impl_tac >- simp []
  >> impl_tac >- simp []
  >> impl_tac >- simp []
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [‘fs’,‘is’,‘restC’] mp_tac)
  >> simp []
QED
