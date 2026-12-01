Theory CL3_Model_Inductives_ContInst_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL_Verify_Denote_1 CL_Verify_Denote_Lemmas_1 CL_Verify_InferLemmas_1 CL_Verify_InferLeaves_1
  CLT_Kernel_ExprOps CLT_Verify_Level CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Reading_SubstFvars_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_ContInst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.instTau  Model_Inductives_ContInst.lean:143 *)
Definition CL_Model_instTau_def:
  (CL_Model_instTau : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> 'V CL_Model_LfpDatum -> CL_Level list -> num -> CL_Expr list -> num -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (D:'V CL_Model_LfpDatum)
    (us:CL_Level list)
    (hi:num)
    (ds:CL_Expr list) =
    CL_Model_substTau (LENGTH ds + D.k) hi
      (\(q:num).
         CL_Option_getD (CL_Verify_denote (FST mp) env phi hi (CL_Model_instS D us ds q)) CL_Term_Term_prf)
End

(* Lean: ConLeche.Model.instS_read  Model_Inductives_ContInst.lean:165 *)
Theorem CL_Model_instS_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum) (lps:CL_Name list).
          (!(mm:num).
             mm < D.k ==>
             (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                cv.levelParams = lps)) ==>
          (!(us:CL_Level list).
             LENGTH us = LENGTH lps ==>
             (!(hi:num) (ds:CL_Expr list).
                (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                (!(dsa:CL_Term_Term list).
                   CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                   (!(q:num).
                      q < LENGTH ds + D.k ==>
                      CL_Expr_WScoped hi (CL_Model_instS D us ds q) /\
                      CL_Expr_looseBVarsBounded 0 (CL_Model_instS D us ds q) /\
                      CL_Verify_denote (FST mp) env phi hi (CL_Model_instS D us ds q) =
                        SOME
                          (if q < LENGTH ds then
                             CL_List_getD dsa q CL_Term_instInhabitedTerm
                           else
                             CL_Term_Term_mkAppN
                               (FST mp (CL_Model_LfpDatum_member D (q - LENGTH ds))
                                  (CL_Level_substFn phi lps us))
                               dsa)))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  Cases_on `q < LENGTH ds` >> simp [CL_Model_instS_def]
  >- (`MEM (CL_List_getD ds q CL_instInhabitedExpr) ds` by
        simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM] >>
      imp_res_tac CL_Verify_DenoteSpine_getD >> metis_tac []) >>
  `q - LENGTH ds < D.k` by
    (qpat_x_assum `q < LENGTH ds + D.k` mp_tac >>
     qpat_x_assum `~(q < LENGTH ds)` mp_tac >> decide_tac) >>
  qpat_x_assum `!mm. mm < D.k ==> _`
    (qspec_then `q - LENGTH ds` mp_tac) >> simp [] >> strip_tac >>
  conj_tac >-
    (irule CL_Expr_WScoped_mkAppN >> simp [CL_Expr_WScoped_def] >> metis_tac []) >>
  conj_tac >-
    (irule CL_looseBVarsBounded_mkAppN >>
     simp [CL_Expr_looseBVarsBounded_def] >> metis_tac []) >>
  `CL_Verify_denote (FST mp) env phi hi
      (CL_Expr_const (CL_Model_LfpDatum_member D (q - LENGTH ds)) us) =
    SOME (FST mp (CL_Model_LfpDatum_member D (q - LENGTH ds))
      (CL_Level_substFn phi lps us))` by
    (drule CL_Verify_denote_const >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  metis_tac [CL_Verify_denote_mkAppN]
QED
