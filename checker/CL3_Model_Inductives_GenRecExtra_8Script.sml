Theory CL3_Model_Inductives_GenRecExtra_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Model_Env_Laws CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockInstall CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Semantics_Tower_TowerKit CLT_Verify_Denote CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_GenRecPre_1 CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3
  CL3_Model_Inductives_GenRecPre_4 CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6
  CL3_Model_Inductives_GenRecPre_7 CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9
  CL3_Model_Inductives_GenRecPre_10 CL3_Model_Inductives_GenRecPre_11 CL3_Model_Inductives_GenRecPre_12
  CL3_Model_Inductives_GenRecPre_13 CL3_Model_Inductives_GenRecPre_14 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Denote_TeleOpen_1 CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2
  CL3_Model_Inductives_BlockDeclRun_3 CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_IndPointKit_1
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_IndTele_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_GenRecExtra_1
  CL3_Model_Inductives_GenRecExtra_2 CL3_Model_Inductives_GenRecExtra_3 CL3_Model_Inductives_GenRecExtra_4
  CL3_Model_Inductives_GenRecExtra_5 CL3_Model_Inductives_GenRecExtra_6 CL3_Model_Inductives_GenRecExtra_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* GenRecExtra_7 was built with a second, identical copy of GenMemAt. *)
Theorem genMemAt_bridge[local]:
  CL3_Model_Inductives_GenRecExtra_7$CL_Model_GenMemAt =
  CL3_Model_Inductives_GenRecExtra_5$CL_Model_GenMemAt
Proof
  simp [FUN_EQ_THM, CL3_Model_Inductives_GenRecExtra_7Theory.CL_Model_GenMemAt_def,
        CL3_Model_Inductives_GenRecExtra_5Theory.CL_Model_GenMemAt_def]
QED

(* Lean: ConLeche.Model.genMem_P  Model_Inductives_GenRecExtra.lean:718 *)
Theorem CL_Model_genMem_P:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData).
CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
(!(Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
 CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
 (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_GenClsSplit L envC pp out mpC d Dc mc cvc psi rho) ==>
 (!(isRec:bool) (cvT:CL_ConstantVal) (j:num) (i:num) (t:num) (ctor:CL_ConstantVal # num).
  CL3_Model_Inductives_GenRecExtra_5$CL_Model_GenMemAt L envC mpC d pp out isRec cvT j i t ctor ==>
  (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). oEL j (CL_tgtRs out) = SOME r ==>
   (CL_Model_tgtMajor out j).member = SOME t ==>
(!(psi:CL_Name -> num) (psij:CL_Name -> num).
 (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
 (!(rho:num -> 'V) (xs:CL_Term_Term list) (a:CL_Term_Term) (restR:CL_Term_Term). LENGTH xs = CL_BlockShape_majorIdxAt pp j ==> CL_Model_TeleFitPA L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j) (xs ++ [a]) restR ==>  CL_Semantics_interp L rho (a) = CL_SetTheory_pt L ==>
   (!(ys:CL_Term_Term list). CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) (ys)) = CL_SetTheory_pt L))))))))
Proof
  rpt strip_tac >>
  ‘CL_Model_BlockData_w d psi = 0’ by
    (CCONTR_TAC >>
     mp_tac (Q.SPEC ‘L’ CL_Model_genMem_ne_pt) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘FF’,‘env1’,‘envC’,‘pp’,‘nestedBit’,‘pos’,‘block’,‘out’,‘mpC’] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspec_then ‘d’ mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘Dc’,‘mc’,‘cvc’,‘R’] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘isRec’,‘cvT’,‘j’,‘i’,‘t’,‘ctor’] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then ‘r’ mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then ‘psi’ mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘rho’,‘xs’,‘a’,‘restR’] mp_tac) >>
     simp []) >>
  ‘CL_Model_BlockData_w d psij = CL_Model_BlockData_w d psi’ by
    (qpat_x_assum ‘CL3_Model_Inductives_GenRecExtra_5$CL_Model_GenMemAt _ _ _ _ _ _ _ _ _ _ _ _’ mp_tac >>
     simp [CL3_Model_Inductives_GenRecExtra_5Theory.CL_Model_GenMemAt_def] >> strip_tac >>
     mp_tac (Q.SPEC ‘L’ CL_Model_lfpW_congr) >>
     impl_tac >- fs [] >>
     disch_then (qspecl_then [‘envC’, ‘mpC’] mp_tac) >>
     impl_tac >- fs [] >>
     disch_then (qspec_then ‘CL_Model_BlockData_toLfp d’ mp_tac) >>
     impl_tac >- fs [] >>
     disch_then (qspec_then ‘t’ mp_tac) >>
     impl_tac >- fs [CL_Model_BlockData_toLfp_def] >>
     disch_then (qspecl_then [‘cvT’, ‘CL_blockCapsAt pp t isRec’] mp_tac) >>
     impl_tac >- fs [CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_member_def,
                     CL_Model_BlockData_memberName_def] >>
     disch_then (qspecl_then [‘psij’, ‘psi’] mp_tac) >>
     fs [CL_Model_BlockData_toLfp_def]) >>
  mp_tac (Q.SPEC ‘L’ (REWRITE_RULE [genMemAt_bridge] CL_Model_genMemCtor_pt)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘envC’,‘pp’,‘out’,‘mpC’] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘d’,‘isRec’,‘cvT’,‘j’,‘i’,‘t’,‘ctor’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘psij’ mp_tac) >>
  impl_tac >- metis_tac [] >>
  disch_then (qspecl_then [‘rho’,‘ys’] ACCEPT_TAC)
QED

(* Lean: ConLeche.Model.genMem_residual  Model_Inductives_GenRecExtra.lean:747 *)
Theorem CL_Model_genMem_residual:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (isRec:bool) (cvT:CL_ConstantVal) (j:num) (i:num) (t:num) (ctor:CL_ConstantVal # num).
          CL3_Model_Inductives_GenRecExtra_5$CL_Model_GenMemAt L envC mpC d pp out isRec cvT j i t ctor ==>
          (!(psi:CL_Name -> num) (psij:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
             (!(rho:num -> 'V) (ys:CL_Term_Term list) (restC:CL_Term_Term).
                LENGTH ys = d.nP + SND ctor ==>
                CL_Model_TeleFitPA L rho (CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psij) ys
                  restC ==>
                (!(Ha:CL_Term_Term) (cargsa:CL_Term_Term list).
                   restC = CL_Term_Term_mkAppN Ha cargsa ==>
                   LENGTH cargsa = d.nP + LENGTH (d.esF t i psi) ==>
                   (!(q:num).
                      q < LENGTH (d.esF t i psi) ==>
                      CL_Semantics_interp L rho (CL_List_getD cargsa (d.nP + q) CL_Term_instInhabitedTerm) =
                        CL_Semantics_interp L
                          (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) ys) rho)
                          (CL_List_getD (d.esF t i psi) q CL_Term_instInhabitedTerm)))))))
Proof
  rpt strip_tac >>
  qpat_x_assum ‘CL3_Model_Inductives_GenRecExtra_5$CL_Model_GenMemAt _ _ _ _ _ _ _ _ _ _ _ _’ mp_tac >>
  simp [CL3_Model_Inductives_GenRecExtra_5Theory.CL_Model_GenMemAt_def, CL_Model_BlockCtorFacts_def,
        CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >>
  strip_tac >>
  qabbrev_tac ‘B = CL_Model_ctorBodyAVI L envC (FST mpC)
                    (CL_Model_BlockData_memberName d t) d.nP (SND ctor) psij (d.esF t i psij)’ >>
  ‘CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psij =
     CL_Semantics_mkPisAV (d.dsF t i psij) B’ by
    (UNABBREV_ALL_TAC >>
     qpat_x_assum ‘!p. CL_Verify_denote _ _ p 0 _ = SOME (CL_Semantics_mkPisAV _ _)’
       (qspec_then ‘psij’ mp_tac) >>
     qpat_x_assum ‘!p. CL_Verify_denote _ _ p 0 _ = SOME (CL_Model_blockRecCtorTy _ _ _ _ _ _)’
       (qspec_then ‘psij’ mp_tac) >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac [optionTheory.SOME_11]) >>
  ‘d.esF t i psij = d.esF t i psi’ by metis_tac [] >>
  ‘LENGTH (d.dsF t i psij) = d.nP + SND ctor’ by
    (qpat_x_assum ‘!p. LENGTH (d.dsF t i p) = _’ (qspec_then ‘psij’ mp_tac) >>
     simp [ADD_COMM]) >>
  ‘CL_Model_PiTeleAV (d.nP + SND ctor)
     (CL_Semantics_mkPisAV (d.dsF t i psij) B) (REVERSE (d.dsF t i psij)) B’ by
    (qpat_x_assum ‘LENGTH (d.dsF t i psij) = _’ (SUBST1_TAC o SYM) >>
     MATCH_ACCEPT_TAC CL_Model_piTeleAV_mkPisAV) >>
  ‘restC = CL_Term_Term_instSeq ys (d.nP + SND ctor - 1) B’ by
    (qpat_x_assum ‘CL_Model_blockRecCtorTy _ _ _ _ _ _ = _’ (fn eq =>
       qpat_x_assum ‘CL_Model_TeleFitPA _ _ _ _ _’ (assume_tac o REWRITE_RULE [eq])) >>
     drule_all_then ACCEPT_TAC CL_Model_teleFitPA_rest_eq) >>
  qabbrev_tac ‘f = CL_Term_Term_instSeq ys (d.nP + SND ctor - 1)’ >>
  qabbrev_tac ‘bs = CL_Model_paramBvars d.nP (SND ctor)’ >>
  ‘CL_Term_Term_mkAppN Ha cargsa =
   CL_Term_Term_mkAppN (f (FST mpC (CL_Model_BlockData_memberName d t) psij))
     (MAP f (bs ++ d.esF t i psij))’ by
    (UNABBREV_ALL_TAC >>
     qpat_x_assum ‘restC = CL_Term_Term_mkAppN _ _’ (SUBST1_TAC o SYM) >>
     asm_rewrite_tac [CL_Model_ctorBodyAVI_def, CL_Model_instSeqAV_mkAppN] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC) >>
  ‘LENGTH bs = d.nP’ by
    (UNABBREV_ALL_TAC >> simp [CL_Model_paramBvars_def, LENGTH_COUNT_LIST]) >>
  ‘LENGTH cargsa = LENGTH (MAP f (bs ++ d.esF t i psij))’ by fs [] >>
  ‘cargsa = MAP f (bs ++ d.esF t i psij)’ by
    (drule_all_then (ACCEPT_TAC o CONJUNCT2) CL_Term_Term_mkAppN_inj) >>
  ‘CL_List_getD cargsa (d.nP + q) CL_Term_instInhabitedTerm =
     f (CL_List_getD (d.esF t i psi) q CL_Term_instInhabitedTerm)’ by
    (qpat_x_assum ‘cargsa = MAP _ _’ SUBST1_TAC >>
     fs [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, EL_APPEND_EQN]) >>
  ‘q + pp.nP = d.nP + q’ by fs [ADD_COMM] >>
  qpat_x_assum ‘q + pp.nP = _’ SUBST1_TAC >>
  qpat_x_assum ‘CL_List_getD cargsa _ _ = f _’ SUBST1_TAC >>
  qunabbrev_tac ‘f’ >>
  qpat_x_assum ‘LENGTH ys = _’ (fn th =>
    fs [GSYM th, CL_Model_interp_instSeq, CL_Model_chain_def,
        CL_Model_consN_eq_consList])
QED
