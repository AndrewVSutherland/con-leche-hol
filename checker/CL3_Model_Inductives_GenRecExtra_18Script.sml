Theory CL3_Model_Inductives_GenRecExtra_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_StructParts CLT_Model_Env_Laws CLT3_Kernel_Inductives_RecCheck
  CLT_Semantics_Tower_TowerKit CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote CL3_Verify_Denote_TeleOpen_1
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_IndPointKit_1
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Verify_Level_1 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_GenRecExtra_1
  CL3_Model_Inductives_GenRecExtra_2 CL3_Model_Inductives_GenRecExtra_3 CL3_Model_Inductives_GenRecExtra_4
  CL3_Model_Inductives_GenRecExtra_7 CL3_Model_Inductives_GenRecExtra_9 CL3_Model_Inductives_GenRecExtra_14
  CL3_Model_Inductives_GenRecExtra_16 CL3_Model_Inductives_GenRecExtra_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* helper: the shape part of Lean's genOut_caps, restated with the defined GenClsRd
   (CL_Model_genOut_caps has GenClsRd as a free variable) *)
Theorem genOut_shape_local[local]:
  !L envC mpC d Dc mc cvc pp out j cvI i ctor.
    CL_Model_EnvModelM L envC (FST mpC) (SND mpC) /\
    CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI /\
    oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
    ?bs es.
      CL_Expr_stripPis ((CL_Model_tgtMajor out j).nPc + SND ctor) (FST ctor).type =
        SOME (bs, CL_Expr_mkAppN (CL_Expr_const (CL_Model_tgtMajor out j).ind
                                   (MAP CL_Level_param (FST ctor).levelParams))
                    (CL_structPsAt (SND ctor) (CL_Model_tgtMajor out j).nPc ++ es))
Proof
  rpt strip_tac >>
  gvs [CL_Model_GenClsRd_def, CL_Model_EnvModelM_def] >>
  last_x_assum drule >> strip_tac >>
  last_x_assum (drule_then strip_assume_tac) >>
  gvs [CL_Model_LfpCaps_def] >>
  first_x_assum (drule_then drule) >> strip_tac >> gvs [] >> metis_tac []
QED

fun asm_with c tac = first_x_assum (fn th =>
  if is_forall (concl th) andalso
     can (find_term (fn t => is_const t andalso fst (dest_const t) = c)) (concl th)
  then tac th else NO_TAC);

(* Lean: ConLeche.Model.genOut_residual  Model_Inductives_GenRecExtra.lean:1573 *)
Theorem CL_Model_genOut_residual:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          (!(j:num) (cvI:CL_ConstantVal).
             CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
                (!(psij:CL_Name -> num) (TVja:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME TVja ==>
                   (!(rho:num -> 'V) (ys:CL_Term_Term list) (restC:CL_Term_Term).
                      LENGTH ys = (CL_Model_tgtMajor out j).nPc + SND ctor ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      (?(Es:CL_Term_Term list).
                         restC =
                           CL_Term_Term_mkAppN (FST mpC (CL_Model_tgtMajor out j).ind psij)
                             (MAP (CL_Term_Term_instSeq ys ((CL_Model_tgtMajor out j).nPc + SND ctor - 1))
                                (CL_Model_paramBvars (CL_Model_tgtMajor out j).nPc (SND ctor) ++ Es)) /\
                         (!(psi:CL_Name -> num).
                            LENGTH (CL_Model_paramBvars (CL_Model_tgtMajor out j).nPc (SND ctor) ++ Es) =
                              (CL_Model_tgtMajor out j).nPc +
                                LENGTH
                                  ((CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psi)))))))))
Proof
  rpt strip_tac >>
  drule_all genOut_shape_local >> strip_tac >>
  ‘?caps. CL_Env_findQ envC (CL_Model_tgtMajor out j).ind = SOME (CL_ConstantInfo_indInfo cvI caps) /\
   (FST ctor).levelParams = cvI.levelParams /\
   (CL_Model_tgtMajor out j).nPc = LENGTH (CL_Model_tgtMajor out j).ds’
     by (gvs [CL_Model_GenClsRd_def] >> metis_tac []) >>
  drule CL_Model_denote_ctorShape >>
  disch_then (drule_at (Pos (el 2))) >>
  simp [CL_ConstantInfo_toConstantVal_def] >>
  disch_then drule >> strip_tac >>
  gvs [CL_Level_substFn_param_self] >>
  qexists_tac ‘Es’ >> conj_tac
  >- (qspecl_then [‘pps’, ‘CL_Term_Term_mkAppN (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) (CL_Model_tgtMajor out j).ind psij)
         (CL_Model_paramBvars (LENGTH (CL_Model_tgtMajor out j).ds) (SND ctor) ++ Es)’] assume_tac CL_Model_piTeleAV_mkPisAV >>
      drule_then drule CL_Model_teleFitPA_rest_eq >>
      disch_then (qspecl_then [‘ys’,‘rho’,‘restC’] mp_tac) >> simp [] >>
      disch_then kall_tac >> simp [CL_Model_instSeqAV_mkAppN] >>
      drule_all CL_Model_instSeq_acval >> strip_tac >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >> rpt (MK_COMB_TAC ORELSE ABS_TAC) >>
      TRY REFL_TAC >> first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >>
  qpat_x_assum ‘CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  asm_with "oEL" (drule_then strip_assume_tac) >>
  qpat_x_assum ‘CL_Model_LfpCover _ _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Model_LfpCover_def]) >>
  qpat_x_assum ‘!D. MEM D _ ==> CL_Model_LfpOwn _ _’ (drule_then (strip_assume_tac o REWRITE_RULE [CL_Model_LfpOwn_def])) >>
  asm_with "CL_Expr_stripPis" (drule_then (drule_then strip_assume_tac)) >> gvs [] >>
  qpat_x_assum ‘CL_Expr_mkAppN _ _ = CL_Expr_mkAppN _ _’ (mp_tac o Q.AP_TERM ‘CL_Expr_getAppArgs’) >>
  simp [CL_Expr_getAppArgs_mkAppN] >> simp [Once CL_Expr_getAppArgs_def] >> strip_tac >>
  first_x_assum (qspec_then ‘psi’ mp_tac) >>
  qpat_x_assum ‘_ = args’ (SUBST1_TAC o SYM) >>
  simp [CL_Model_paramBvars_def, CL_structPsAt_def, rich_listTheory.LENGTH_COUNT_LIST]
QED
