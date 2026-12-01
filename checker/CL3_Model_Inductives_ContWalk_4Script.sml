Theory CL3_Model_Inductives_ContWalk_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Level CLT_SetTheory_Core CL3_Model_Inductives_FamilyRun_1
  CL3_Model_Inductives_FamilyRun_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.grpMember  Model_Inductives_ContWalk.lean:171 *)
Theorem CL_Model_grpMember:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
                   CL_Model_GrpWf env ctx D hi us ds grp ==>
                   (!(p:CL_Name # CL_Expr).
                      MEM p grp ==>
                      (?(mm:num).
                         mm < D.k /\
                         FST p = CL_Model_LfpDatum_member D mm /\
                         CL_List_idxOf (FST p) D.names = mm /\
                         (?(cv:CL_ConstantVal) (caps:CL_IndCaps) (ty:CL_Expr) (nI:num).
                            CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                              SOME (CL_ConstantInfo_indInfo cv caps) /\
                            cv.levelParams = lps /\
                            CL_Model_FormerRead L env mp D mm ty /\
                            CL_NestInstFacts ctx hi
                              (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey)
                              lps
                              ty
                              nI
                              (SND p) /\
                            CL_Rules_CertsF env hi (CL_Expr_instantiateLevelParams lps us ty) ds))))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_GrpWf _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_GrpWf_def] >> strip_tac >>
  qpat_x_assum `!q. MEM q grp ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
  `CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
     SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
  `cv.levelParams = lps` by metis_tac [optionTheory.SOME_11, CL_ConstantInfo_11] >>
  `CL_Model_FormerRead L env mp D mm' ty` by metis_tac [CL_Model_familyRead] >>
  `CL_List_idxOf (FST p) D.names = mm'` by metis_tac [CL_Model_idxOf_member] >>
  metis_tac []
QED
