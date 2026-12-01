Theory CL3_Model_Inductives_GenOutFacts_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Inductives_RecCheck
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_ExprOps
  CLT3_Kernel_Inductives_Positivity CLT_Verify_Level CLT_Verify_Denote CLT3_Kernel_Error CLT_Semantics_Interp
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Env CLT_Kernel_Level CLT_Model_Currency
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetClass_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_TargetOutIdx_1 CL3_Model_Inductives_TargetOutIdx_2
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genOutParamsLen  Model_Inductives_GenOutFacts.lean:42 *)
Theorem CL_Model_genOutParamsLen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_Model_LfpCover L envC (SND mpC) [] ==>
       (!(M:CL_TargetMajor) (D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
          CL_Model_TgtOutCls L envC (SND mpC) M D mm cvI ==>
          CL_targetCtorsOf (CL_mkFEnv envC) M.ind = SOME (M.nPc, M.ctors) ==>
          LENGTH M.ds = M.nPc ==>
          (!(psi:CL_Name -> num).
             LENGTH (D.params (CL_Level_substFn psi cvI.levelParams M.lvls)) = LENGTH M.ds)))
Proof
  rpt strip_tac >>
  gvs[CL_Model_TgtOutCls_def] >>
  qpat_x_assum `CL_targetCtorsOf _ _ = _` mp_tac >>
  simp[CL_Model_targetCtorsOf_mkFEnv] >> strip_tac >>
  qpat_x_assum `CL_Model_LfpCover _ _ _ _` mp_tac >>
  simp[CL_Model_LfpCover_def] >> strip_tac >>
  qpat_x_assum `!D. MEM D _ ==> CL_Model_LfpOwn _ _` (drule_then strip_assume_tac) >>
  fs[CL_Model_LfpOwn_def] >>
  Cases_on `M.ctors = []`
  >- (qpat_x_assum `CL_Model_LfpDatum_member D mm = M.ind` (fn th => fs[GSYM th]) >>
      qpat_x_assum `!c. c < D.k ==> !nP'. CL_nestContainer _ _ = SOME (nP', []) ==> _` (mp_tac o Q.SPEC `mm`) >>
      impl_tac >- fs[] >>
      disch_then (qspec_then `M.nPc` mp_tac) >> impl_tac >- fs[] >>
      strip_tac >> metis_tac[])
  >> `CL_Model_LfpCtorReads L (FST mpC) envC D` by
       (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >> simp[CL_Model_EnvModelM_def] >>
        strip_tac >>
        qpat_x_assum `!D. MEM D _ ==> CL_Model_LfpClause _ _ _ /\ _` (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC)
  >> `0 < D.nctors mm` by (Cases_on `M.ctors` >> fs[])
  >> fs[CL_Model_LfpCtorReads_def]
  >> first_x_assum (fn th =>
       if is_forall (concl th) andalso can (find_term (same_const ``CL_Expr_hasFvar``)) (concl th)
       then qspec_then `mm` mp_tac th else NO_TAC)
  >> impl_tac >- fs[]
  >> disch_then (qspec_then `0` mp_tac)
  >> impl_tac >- fs[]
  >> strip_tac
  >> first_x_assum (fn th =>
       if is_forall (concl th) andalso can (find_term (same_const ``EL``)) (concl th)
          andalso not (can (find_term (same_const ``CL_Expr_hasFvar``)) (concl th))
          andalso not (can (find_term (same_const ``CL_nestContainer``)) (concl th))
       then qspec_then `0` mp_tac th else NO_TAC)
  >> impl_tac >- fs[]
  >> strip_tac >> gvs[]
  >> metis_tac[]
QED

(* Lean: ConLeche.Model.genOutIdxLen  Model_Inductives_GenOutFacts.lean:65 *)
Theorem CL_Model_genOutIdxLen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(M:CL_TargetMajor) (D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
          CL_Model_TgtOutCls L envC (SND mpC) M D mm cvI ==>
          (!(FF:num) (sI:CL_Level).
             CL_targetOutsideInst_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv envC) M.ind
               M.lvls
               M.ds =
               CL_Except_ok (M.nIdx, sI) ==>
             (!(psi:CL_Name -> num).
                LENGTH (D.params (CL_Level_substFn psi cvI.levelParams M.lvls)) = LENGTH M.ds ==>
                LENGTH (D.ids mm (CL_Level_substFn psi cvI.levelParams M.lvls)) = M.nIdx))))
Proof
  rpt strip_tac >>
  drule_all (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] CL_Model_TgtOutCls_outsideInst) >> strip_tac >>
  `mm < D.k /\ MEM D (SND mpC)` by gvs[CL_Model_TgtOutCls_def] >>
  `LENGTH (D.pars mm (CL_Level_substFn psi cvI.levelParams M.lvls)) =
   LENGTH (D.params (CL_Level_substFn psi cvI.levelParams M.lvls))` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >> simp[Once CL_Model_EnvModelM_def] >>
     strip_tac >> first_x_assum drule >> simp[CL_Model_LfpClause_def]) >>
  qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _` mp_tac >>
  simp[CL_Model_FormerRead_def] >> strip_tac >>
  first_x_assum (qspec_then `CL_Level_substFn psi cvI.levelParams M.lvls` strip_assume_tac) >>
  drule CL_Model_instPis_count_of_read >> disch_then drule_all >> gvs[]
QED

(* Lean: ConLeche.Model.nestInstType_count  Model_Inductives_GenOutFacts.lean:84 *)
Theorem CL_Model_nestInstType_count:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envK:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envK (FST mk) /\ CL_Model_EnvModelM L envK (FST mk) (SND mk) ==>
          (!(M:CL_TargetMajor) (D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
             CL_Model_TgtOutCls L envC (SND mpC) M D mm cvI ==>
             (!(ty:CL_Expr).
                CL_Model_FormerRead L envK mk D mm ty ==>
                (!(ctx:CL_NestCtx) (hi:num) (FF:num) (key:CL_NestKey) (nI:num) (cty:CL_Expr).
                   CL_NestInstFacts ctx hi key cvI.levelParams ty nI cty ==>
                   (!(us':CL_Level list) (ds':CL_Expr list) (nIdx:num) (sI:CL_Level).
                      CL_targetOutsideInst_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv envC)
                        M.ind
                        us'
                        ds' =
                        CL_Except_ok (nIdx, sI) ==>
                      LENGTH key.ds = LENGTH ds' ==>
                      nI = nIdx))))))
Proof
  rpt strip_tac >>
  drule_all (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] CL_Model_TgtOutCls_outsideInst) >> strip_tac >>
  qpat_x_assum `CL_Model_FormerRead L envC _ _ _ _` mp_tac >>
  simp[CL_Model_FormerRead_def] >> strip_tac >>
  qpat_x_assum `CL_Model_FormerRead L envK _ _ _ _` mp_tac >>
  simp[CL_Model_FormerRead_def] >> strip_tac >>
  qpat_x_assum `!psi. ?ab u. CL_Verify_denote (FST mpC) _ _ _ _ = _ /\ _`
    (qspec_then `\x. 0` (qx_choosel_then [`abI`,`uI`] strip_assume_tac)) >>
  qpat_x_assum `!psi. ?ab u. CL_Verify_denote (FST mk) _ _ _ _ = _ /\ _`
    (qspec_then `\x. 0` (qx_choosel_then [`abK`,`uK`] strip_assume_tac)) >>
  qpat_x_assum `CL_NestInstFacts _ _ _ _ _ _ _` mp_tac >>
  simp[CL_NestInstFacts_def] >> strip_tac >>
  qpat_x_assum `CL_Verify_denote (FST mk) _ _ _ _ = _`
    (drule_then drule_all o MATCH_MP CL_Model_instPis_count_of_read) >>
  qpat_x_assum `CL_Verify_denote (FST mpC) _ _ _ _ = _`
    (drule_then drule_all o MATCH_MP CL_Model_instPis_count_of_read) >>
  rpt strip_tac >> gvs[]
QED
