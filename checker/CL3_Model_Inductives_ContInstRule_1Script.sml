Theory CL3_Model_Inductives_ContInstRule_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps CL_Model_OpenedCtx_1
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Prelude CLT_Verify_Level CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2
  CL3_Model_Inductives_ContInst_3 CL3_Model_Inductives_ContInst_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem instCtor_strip_mkPis[local]:
  LENGTH pps = n ==>
  CL_Semantics_stripPisAV n (CL_Semantics_mkPisAV pps b) = SOME (pps,b)
Proof
  disch_then (SUBST1_TAC o SYM) >> REWRITE_TAC [CL_Model_stripPisAV_mkPisAV]
QED

(* Lean: ConLeche.Model.instCtor_open  Model_Inductives_ContInstRule.lean:50 *)
Theorem CL_Model_instCtor_open:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             ALL_DISTINCT lps ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(c:num) (j:num).
                         c < D.k ==>
                         j < D.nctors c ==>
                         (!(cv:CL_ConstantVal) (nF:num) (iT:CL_Name).
                            CL_Env_findQ env (D.ctorName c j) =
                              SOME (CL_ConstantInfo_ctorInfo cv (LENGTH ds) nF iT) ==>
                            (!(crest:CL_Expr).
                               CL_instPisWith ds (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                                 SOME crest ==>
                               (!(fvsF:CL_Expr list) (cbody:CL_Expr).
                                  CL_openPisAtFvars nF crest hi = SOME (fvsF, cbody) ==>
                                  cv.levelParams = lps /\
                                  (?(ab:CL_Term_Term list).
                                     CL_Semantics_FieldsEqOn L
                                       (REVERSE
                                          (D.params (CL_Level_substFn phi lps us) ++
                                             CL_Model_LfpDatum_holeTys D (CL_Level_substFn phi lps us)))
                                       ab
                                       (D.fields (CL_Level_substFn phi lps us) c j) /\
                                     LENGTH ab = nF /\
                                     CL_Model_readOpenedDoms (FST mp) env phi hi fvsF =
                                       CL_Term_Term_substTele (CL_Model_instTau L env mp phi D us hi ds) 0
                                         ab /\
                                     (!(l:num) (x:CL_Expr).
                                        oEL l fvsF = SOME x ==>
                                        CL_Verify_denote (FST mp) env phi (hi + l) (CL_Expr_fvarTypeD x) =
                                          SOME
                                            (CL_List_getD
                                               (CL_Term_Term_substTele
                                                  (CL_Model_instTau L env mp phi D us hi ds)
                                                  0
                                                  ab)
                                               l
                                               CL_Term_instInhabitedTerm)) /\
                                     CL_Verify_denote (FST mp) env phi (hi + nF) cbody =
                                       SOME
                                         (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds)
                                            (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
                                               (D.resIdx (CL_Level_substFn phi lps us) c j))
                                            nF) /\
                                     CL_Verify_denote (FST mp) env phi hi crest =
                                       SOME
                                         (CL_Semantics_mkPisAV
                                            (CL_Term_Term_substTele
                                               (CL_Model_instTau L env mp phi D us hi ds)
                                               0
                                               ab)
                                            (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds)
                                               (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
                                                  (D.resIdx (CL_Level_substFn phi lps us) c j))
                                               nF)))))))))))))
Proof
  let
    fun spec xs = disch_then (qspecl_then xs mp_tac)
    val premise = impl_tac >- first_assum ACCEPT_TAC
  in
    rpt (gen_tac ORELSE disch_tac) >>
    qspec_then `L` mp_tac CL_Model_instCtor_read >>
    premise >> spec [`env`, `phi`, `mp`] >> premise >>
    spec [`D`] >> premise >> spec [`lps`] >> premise >> premise >>
    spec [`us`] >> premise >> spec [`hi`, `ds`] >> premise >>
    spec [`dsa`] >> premise >> premise >> spec [`c`, `j`] >>
    premise >> premise >> spec [`cv`, `nF`, `iT`] >> premise >>
    disch_then (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `crestRead` (qx_choose_then `ab` strip_assume_tac))) >>
    `crestRead = crest` by metis_tac [optionTheory.SOME_11] >>
    pop_assum SUBST_ALL_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `ab` >>
    drule_all CL_Model_denote_openPis >> strip_tac >>
    imp_res_tac CL_Verify_openPisAtFvars_length >>
    gvs [instCtor_strip_mkPis, CL_Model_substTele_length] >>
    rpt conj_tac
    >- (irule CL_Model_readOpenedDoms_eq >> simp [CL_Model_substTele_length])
    >> rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
    simp [CL_List_getD_def, CL_Option_getD_def]
  end
QED
