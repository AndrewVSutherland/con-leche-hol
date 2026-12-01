Theory CL3_Model_Inductives_GenRecExtra_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpW_congr  Model_Inductives_GenRecExtra.lean:91 *)
Theorem CL_Model_lfpW_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mpC) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ envC (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                   (!(q:CL_Name). MEM q cv.levelParams ==> psi1 q = psi2 q) ==> D.w psi1 = D.w psi2)))))
Proof
  rpt strip_tac >>
  ‘CL_Model_LfpReads L (FST mpC) envC D’ by
    (qpat_x_assum ‘CL_Model_EnvModelM _ _ _ _’ mp_tac >>
     simp [CL_Model_EnvModelM_def] >>
     disch_then (qspec_then ‘D’ mp_tac o List.last o CONJUNCTS) >>
     simp []) >>
  qpat_x_assum ‘CL_Model_LfpReads _ _ _ _’ mp_tac >>
  simp [CL_Model_LfpReads_def] >>
  disch_then (qspec_then ‘mm’ mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  first_x_assum irule >> simp []
QED
