Theory CL3_Model_Inductives_PosDerivMono_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_ExprOps
  CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.contBlock_facts  Model_Inductives_PosDerivMono.lean:166 *)
Theorem CL_Model_contBlock_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   (!(nPc:num) (L1:(CL_ConstantVal # num) list).
                      CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nPc, L1) ==>
                      (?(lps:CL_Name list).
                         (!(mm':num).
                            mm' < D.k ==>
                            (?(cv1:CL_ConstantVal) (caps1:CL_IndCaps).
                               CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                                 SOME (CL_ConstantInfo_indInfo cv1 caps1) /\
                               cv1.levelParams = lps)) /\
                         (!(psi:CL_Name -> num). LENGTH (D.params psi) = nPc) /\
                         cv.levelParams = lps /\
                         ((?(L':(CL_ConstantVal # num) list).
                             CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nPc, L') /\
                             L' <> []) \/
                          ALL_DISTINCT lps))))))))
Proof
  rpt strip_tac >>
  `CL_Model_ContBlockOk env ctx D` by
    fs [CL_Model_ContCover_def] >>
  qpat_x_assum `CL_Model_ContBlockOk _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_ContBlockOk_def]) >>
  qexists_tac `cv.levelParams` >>
  Cases_on `L1 = []`
  >- (
    qpat_x_assum `!c. c < D.k ==> !p. _ = SOME (p,[]) ==> _`
      (qspec_then `mm` mp_tac) >>
    simp [] >> disch_then (qspec_then `nPc` mp_tac) >>
    simp [] >> strip_tac >> gvs []) >>
  qpat_x_assum `!c. c < D.k ==> ?p l. _`
    (qspec_then `mm` mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  `0 < D.nctors mm` by (Cases_on `L1` >> fs []) >>
  qpat_x_assum `!j. j < D.nctors mm ==> _` (qspec_then `0` mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (fn model =>
    qpat_x_assum `MEM D (SND mp)` (fn mem =>
      let
        val blocks = List.last (CONJUNCTS (REWRITE_RULE [CL_Model_EnvModelM_def] model))
        val reads = List.nth (CONJUNCTS (MATCH_MP blocks mem), 3)
      in strip_assume_tac (REWRITE_RULE [CL_Model_LfpCtorReads_def] reads) end)) >>
  qpat_x_assum `!c. c < D.k ==> !j. j < D.nctors c ==> _`
    (qspec_then `mm` mp_tac) >>
  simp [] >> disch_then (qspec_then `0` mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  `cv.levelParams = (FST (EL 0 L1)).levelParams` by
    (qpat_x_assum `!m. m < D.k ==> ?cvm capsm. _`
       (qspec_then `mm` mp_tac) >> simp []) >>
  simp [] >>
  gen_tac >>
  qpat_x_assum `!p. LENGTH (D.params p) = nPc /\ _`
    (qspec_then `psi` mp_tac) >> simp []
QED
