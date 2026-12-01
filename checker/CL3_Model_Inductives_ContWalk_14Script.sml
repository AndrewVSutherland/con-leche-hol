Theory CL3_Model_Inductives_ContWalk_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_ExprOps CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctor_lps  Model_Inductives_ContWalk.lean:1155 *)
Theorem CL_Model_ctor_lps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             (!(c:num) (j:num).
                c < D.k ==>
                j < D.nctors c ==>
                (!(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
                   CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv nPc nF iT) ==>
                   cv.levelParams = lps)))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpCtorReads L (FST mp) env D` by
    (fs [CL_Model_EnvModelM_def] >> metis_tac []) >>
  qpat_x_assum `CL_Model_LfpCtorReads _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_LfpCtorReads_def] >> strip_tac >>
  qpat_x_assum `!c. c < D.k ==> _` (qspec_then `c` mp_tac) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspec_then `j` mp_tac) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  simp [] >> strip_tac >>
  first_x_assum (qspec_then `c` mp_tac) >>
  simp [] >> strip_tac >>
  metis_tac [CL_ConstantInfo_11, SOME_11]
QED
