Theory CL3_Model_Inductives_BlockRecRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote CLT_Verify_InferLeaves
  CLT3_Kernel_Inductives_BlockShape CL_SetTheory_Derive_Univ_1 CLT_Model_Currency CLT_SetTheory_Derive_TypeU
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Model_Capstone_1 CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Model_Rules_Recompose_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_CtxOkKit_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.constChecked_reads  Model_Inductives_BlockRecRead.lean:76 *)
Theorem CL_Model_constChecked_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (cv0:CL_ConstantVal) (cv:CL_ConstantVal).
          CL_ConstChecked CL_CheckMode_verified FF env cv0 cv ==>
          (?(u:CL_Level).
             !(psi:CL_Name -> num).
               ?(ta:CL_Term_Term).
                 CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta /\
                 (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho ta) /\
                 (!(rho:num -> 'V).
                    L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L (CL_Level_eval psi u))))))
Proof
  rw [CL_ConstChecked_def] >>
  qexists_tac `u` >> gen_tac >>
  `CL_Expr_WScoped 0 cv.type` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Expr_fvarLeaves cv.type = []` by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded cv.type` by simp [CL_Expr_LeavesBounded_def] >>
  `?ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta`
    by metis_tac [CL_Model_acceptedReads_of] >>
  qexists_tac `ta` >> simp [] >>
  `CL_Model_Rules_RulesInputs L env (FST mp) psi`
    by metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Model_WhnfClaim L env (FST mp) psi FF /\ CL_Model_InferClaim L env (FST mp) psi FF`
    by metis_tac [CL_Model_Rules_checkSoundAt] >>
  `CL_Model_InferReads L env (FST mp) psi FF` by metis_tac [CL_Model_inferReads_of] >>
  `CL_Model_SortSemAt L env (FST mp) psi FF` by metis_tac [CL_Model_sortSemAt_of_claims] >>
  `CL_Model_CtxOk L env (FST mp) psi 0 [] cv.type` by metis_tac [CL_Model_CtxOk_nil] >>
  `CL_whnf CL_CheckMode_verified F env FF 0 stype = CL_Except_ok (CL_Expr_sort u)`
    by metis_tac [CL_ensureSortCore_inv] >>
  qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _`
    (mp_tac o SPECL [``0:num``, ``(cv:CL_ConstantVal).type``, ``stype:CL_Expr``,
                      ``u:CL_Level``, ``[]:CL_Term_Term list``, ``ta:CL_Term_Term``]
            o REWRITE_RULE [CL_Model_SortSemAt_def]) >>
  simp [CL_Semantics_Sat_nil] >> metis_tac []
QED

(* Lean: ConLeche.Model.recStage_tyReads  Model_Inductives_BlockRecRead.lean:116 *)
Theorem CL_Model_recStage_tyReads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (?(u:CL_Level).
                !(psi:CL_Name -> num).
                  ?(ta:CL_Term_Term).
                    CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
                    (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho ta) /\
                    (!(rho:num -> 'V).
                       L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L (CL_Level_eval psi u)))))))
Proof
  rw [CL_RecStageG_def] >>
  `?i. oEL i rs = SOME r` by metis_tac [MEM_EL, oEL_EQ_EL] >>
  drule_all CL_RecStage_tyGenAt >>
  simp [CL_RecTyGen_def] >>
  metis_tac [CL_Model_constChecked_reads]
QED

(* Lean: ConLeche.Model.hrd_of_mem  Model_Inductives_BlockRecRead.lean:135 *)
Theorem CL_Model_hrd_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (!(psi:CL_Name -> num) (ta:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta ==>
                (!(rho:num -> 'V).
                   L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta)))) ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==>
             (!(psi:CL_Name -> num).
                ?(ta:CL_Term_Term).
                  CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
                  (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta) /\
                  (!(rho:num -> 'V).
                     L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta))))))
Proof
  rpt strip_tac >>
  drule_all CL_Model_recStage_tyReads >>
  disch_then (qx_choose_then `u` (qspec_then `psi` strip_assume_tac)) >>
  qexists_tac `ta` >>
  simp [CL_Model_WellDenotedTy_def] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
