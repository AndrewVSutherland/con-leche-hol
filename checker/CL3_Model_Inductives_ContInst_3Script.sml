Theory CL3_Model_Inductives_ContInst_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CL_Model_Reading_Levels_2 CLT_Kernel_Name
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CL_Verify_InstLevels_1
  CLT_Prelude CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift
  CLT_Verify_Level CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Reading_SubstFvars_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_ContSubst_1 CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.instCtor_read  Model_Inductives_ContInst.lean:192 *)
Theorem CL_Model_instCtor_read:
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
                            cv.levelParams = lps /\
                            (?(crest:CL_Expr) (ab:CL_Term_Term list).
                               CL_instPisWith ds (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                                 SOME crest /\
                               CL_Semantics_FieldsEqOn L
                                 (REVERSE
                                    (D.params (CL_Level_substFn phi lps us) ++
                                       CL_Model_LfpDatum_holeTys D (CL_Level_substFn phi lps us)))
                                 ab
                                 (D.fields (CL_Level_substFn phi lps us) c j) /\
                               LENGTH ab = nF /\
                               CL_Verify_denote (FST mp) env phi hi crest =
                                 SOME
                                   (CL_Semantics_mkPisAV
                                      (CL_Term_Term_substTele (CL_Model_instTau L env mp phi D us hi ds) 0 ab)
                                      (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds)
                                         (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c)))
                                            (D.resIdx (CL_Level_substFn phi lps us) c j))
                                         (LENGTH ab))))))))))))
Proof
  rpt (gen_tac ORELSE (DISCH_THEN STRIP_ASSUME_TAC))
  >> `CL_Model_LfpCtorReads L (FST mp) env D` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac
     >> simp [CL_Model_EnvModelM_def] >> strip_tac
     >> qpat_x_assum `!D. MEM D (SND mp) ==> _` (qspec_then `D` mp_tac) >> simp [])
  >> qpat_x_assum `CL_Model_LfpCtorReads _ _ _ _` mp_tac
  >> simp [CL_Model_LfpCtorReads_def]
  >> strip_tac
  >> qpat_x_assum `!c. c < D.k ==> _` (qspecl_then [`c`] mp_tac)
  >> impl_tac >- (first_assum ACCEPT_TAC)
  >> disch_then (qspec_then `j` mp_tac)
  >> impl_tac >- (first_assum ACCEPT_TAC)
  >> strip_tac >> gvs []
  >> `cv.levelParams = lps` by
    (qpat_x_assum `!mm. mm < D.k ==> ?cv1 caps. _ /\ cv1.levelParams = cv.levelParams`
       (qspec_then `c` mp_tac) >> simp [] >> strip_tac
     >> qpat_x_assum `!mm. mm < D.k ==> ?cv1 caps. _ /\ cv1.levelParams = lps`
       (qspec_then `c` mp_tac) >> simp [] >> strip_tac >> gvs [])
  >> conj_tac >- (first_assum ACCEPT_TAC)
  >> `!i. i < LENGTH ds + D.k ==>
         CL_Expr_WScoped hi (CL_Model_instS D us ds i) /\
         CL_Expr_looseBVarsBounded 0 (CL_Model_instS D us ds i) /\
         CL_Verify_denote (FST mp) env phi hi (CL_Model_instS D us ds i) =
           SOME (CL_Option_getD (CL_Verify_denote (FST mp) env phi hi
                         (CL_Model_instS D us ds i)) CL_Term_Term_prf)` by
    (gen_tac >> disch_tac
     >> qspecl_then [`L`] mp_tac CL_Model_instS_read >> simp []
     >> disch_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) >> simp []
     >> disch_then (qspecl_then [`D`,`lps`] mp_tac) >> simp []
     >> disch_then (qspec_then `us` mp_tac) >> simp []
     >> disch_then (qspecl_then [`hi`,`ds`] mp_tac)
     >> impl_tac >- (first_assum ACCEPT_TAC)
     >> disch_then (qspec_then `dsa` mp_tac) >> simp []
     >> disch_then (qspec_then `i` mp_tac) >> simp []
     >> strip_tac >> simp [CL_Option_getD_def])
  >> fs []
  >> qpat_x_assum `!psi. LENGTH (D.params psi) = _ /\ _`
       (qspec_then `CL_Level_substFn phi lps us` strip_assume_tac)
  >> qpat_x_assum `CL_nestCanonCrest _ _ _ _ = SOME A` mp_tac
  >> simp [CL_nestCanonCrest_def]
  >> Cases_on `CL_instPisWith (CL_nestPhs (LENGTH ds)) cv.type` >> simp []
  >> disch_tac
  >> rename1 `CL_instPisWith _ _ = SOME t0`
  >> qabbrev_tac `n = LENGTH ds`
  >> qabbrev_tac `a = CL_Expr_instantiateLevelParams lps us A`
  >> qabbrev_tac `tr = CL_Expr_instantiateLevelParams lps us t0`
  >> qabbrev_tac `s = CL_Model_instS D us ds`
  >> `!x. MEM x (CL_nestPhs n) ==> ?i ty. x = CL_Expr_fvar i ty` by
    (rw [CL_nestPhs_def, MEM_MAP] >> metis_tac [])
  >> `CL_instPisWith (CL_nestPhs n) (CL_Expr_instantiateLevelParams lps us cv.type) = SOME tr` by
    (mp_tac (Q.SPECL [`lps`,`us`,`CL_nestPhs n`,`cv.type`,`t0`]
                    CL_Expr_instPisWith_instantiateLevelParams)
     >> simp [CL_Expr_nestPhs_instantiateLevelParams, Abbr `tr`])
  >> `CL_Expr_fvarsBelow n tr` by
    (simp [Abbr `tr`] >> irule CL_Expr_fvarsBelow_instantiateLevelParams'
     >> irule CL_Expr_WScoped_fvarsBelow
     >> qspecl_then [`n`,`CL_nestPhs n`,`cv.type`,`t0`] mp_tac
                    CL_wscoped_instPisWith
     >> simp [CL_Expr_WScoped_of_not_hasFvar]
     >> impl_tac >- (rw [CL_nestPhs_def, MEM_MAP] >> fs [MEM_COUNT_LIST, CL_Expr_WScoped_def])
     >> simp [])
  >> `CL_Expr_fvarsBelow (n + D.k) a` by
    (simp [Abbr `a`] >> irule CL_Expr_fvarsBelow_instantiateLevelParams'
     >> irule CL_Expr_WScoped_fvarsBelow >> irule CL_Expr_WScoped_of_leaves
     >> gen_tac >> disch_tac
     >> qspecl_then [`D.names`,`MAP CL_Level_param lps`,`n`,`cv.type`,`A`] mp_tac
          CL_fvarLeaves_nestCanonCrest
     >> `CL_nestCanonCrest D.names (MAP CL_Level_param lps) n cv.type = SOME A` by
       (simp [CL_nestCanonCrest_def])
     >> simp [] >> disch_then drule >> rw [] >> fs [CL_Expr_WScoped_def])
  >> `!i. i < n + D.k ==> CL_Expr_looseBVarsBounded 0 (s i)` by metis_tac []
  >> `MAP (CL_Expr_substFvars (n + D.k) hi s) (CL_nestPhs n) = ds` by
    (qpat_assum `Abbrev (n = LENGTH ds)` (fn th =>
       simp [LIST_EQ_REWRITE, CL_nestPhs_def, LENGTH_COUNT_LIST,
             GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])
     >> rpt strip_tac >> simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]
     >> `x < n + D.k` by decide_tac
     >> simp [CL_Expr_substFvars_fvar_lt, Abbr `s`, Abbr `n`, CL_Model_instS_def,
              CL_List_getD_def, oEL_THM, CL_Option_getD_def])
  >> `CL_Expr_substFvars (n + D.k) hi s tr = CL_Expr_substFvars (n + D.k) hi s a` by
    (`CL_Expr_fvarsBelow (n + D.k) tr` by
       (irule CL_Expr_fvarsBelow_mono >> qexists_tac `n` >> simp [])
     >> simp [CL_Expr_substFvars_eq_replaceFVars]
     >> `a = CL_Expr_replaceApps (CL_nestCanonSub D.names us n) 0 n tr` by
       (qpat_x_assum `A = CL_Expr_replaceApps _ _ _ _` SUBST_ALL_TAC
        >> qspecl_then [`D.names`,`lps`,`us`,`n`] mp_tac CL_Expr_replaceApps_canon_instantiateLevelParams
        >> simp [CL_Model_map_param_subst] >> disch_then (qspec_then `t0` mp_tac)
        >> simp [Abbr `a`, Abbr `tr`])
     >> pop_assum SUBST1_TAC >> sym_tac
     >> irule CL_Expr_replaceApps_canon_fill >> simp [] >> qexists_tac `ds`
     >> simp [Abbr `n`, Abbr `s`, CL_Model_instS_def, CL_Model_LfpDatum_member_def])
  >> qexistsl_tac [`CL_Expr_substFvars (n + D.k) hi s a`,`ab`]
  >> simp [] >> conj_tac
  >- (qspecl_then [`n + D.k`,`hi`,`s`] mp_tac CL_Expr_substFvars_instPisWith
      >> impl_tac >- (first_assum ACCEPT_TAC)
      >> disch_then (qspecl_then [`CL_nestPhs n`,`CL_Expr_instantiateLevelParams lps us cv.type`,`tr`] mp_tac)
      >> simp [CL_Model_substFvars_of_not_hasFvar, CL_Expr_hasFvar_instantiateLevelParams])
  >> qspec_then `L` mp_tac CL_Model_denote_substFvars
  >> simp [] >> disch_then (qspecl_then [`env`,`phi`,`FST mp`] mp_tac)
  >> simp [] >> disch_then (qspecl_then [`n + D.k`,`hi`,`s`,
        `\q. CL_Option_getD (CL_Verify_denote (FST mp) env phi hi (s q)) CL_Term_Term_prf`] mp_tac)
  >> impl_tac >- (simp [Abbr `s`, Abbr `n`])
  >> disch_then (qspecl_then [`a`,`0`] mp_tac) >> simp []
  >> `CL_Verify_denote (FST mp) env phi (n + D.k) a =
      CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) (n + D.k) A` by
    (simp [Abbr `a`] >> metis_tac [CL_Model_denotePInstLevels])
  >> simp [CL_Term_Term_substAV_mkPisAV, CL_Model_instTau_def, Abbr `s`, Abbr `n`]
QED
