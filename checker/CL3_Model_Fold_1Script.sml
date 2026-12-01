Theory CL3_Model_Fold_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis CLT_Kernel_Name CLT3_Kernel_Basis_Names CLT3_Kernel_Env CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT3_Kernel_CoreDefs CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Verify_Denote_Pinned CLT3_Kernel_TrustAxioms CLT3_Kernel_StdAxioms CLT_Verify_EnvPreds
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Harvest_1
  CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6
  CL3_Model_Harvest_7 CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_AxiomPin_1
  CL3_Model_AxiomPin_2 CL3_Model_AxiomPin_3 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Kernel_StdAxioms_1 CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3
  CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5 CL3_Model_BasisAtBlock_6 CL3_Model_BasisAtBlock_7
  CL3_Model_BasisAtBlock_8 CL3_Model_BasisAtBlock_9 CL3_Model_BasisAtBlock_10 CL3_Semantics_Decl_1
  CL3_Kernel_TrustAxioms_1 CL3_Model_AxiomReduce_1 CL3_Model_AxiomReduce_2 CL3_Model_AxiomReduce_3
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Env_EnvModel_1
  CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3
  CLT3_Kernel_Basis_Quot CLT_Kernel_Basis_Quot CLT_Prelude
  CLT_Kernel_CoreDefs CLT_Model_Env_Laws CL3_Model_Env_Laws_1
  CLT_Verify_Denote_VClosed CLT_Semantics_WellDenoted
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AxiomStepPB  Model_Fold.lean:57 *)
Definition CL_Model_AxiomStepPB_def:
  (CL_Model_AxiomStepPB : 'V CL_SetTheory_ops -> bool) (L:'V CL_SetTheory_ops) <=>
    !(FF:num) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
      (!(cv:CL_ConstantVal) (env2:CL_Env).
         CL_Semantics_DeclAxiomRun FF env cv env2 ==>
         CL_basisNamesOk (CL_Declaration_axiomDecl cv) ==>
         CL_EnvWF env2 ==>
         CL_Model_CoverStepLeaf L env mp env2 cv.name
           (cv.name = CL_quotSoundName \/
            cv.name <> CL_sorryAxName /\ CL_Model_SemPropType L (FST mp) env cv.type))
End

Theorem fold_coverStepLeaf_weaken:
  (Q ==> P) /\ CL_Model_CoverStepLeaf L env mp env2 n P ==>
  CL_Model_CoverStepLeaf L env mp env2 n Q
Proof
  rw [CL_Model_CoverStepLeaf_def] >> metis_tac []
QED

Theorem fold_coverStepLeaf_false:
  CL_Model_CoverStep L env mp env2 /\ ~P ==>
  CL_Model_CoverStepLeaf L env mp env2 n P
Proof
  rw [CL_Model_CoverStep_def, CL_Model_CoverTo_def,
      CL_Model_CoverStepLeaf_def] >> metis_tac []
QED

Theorem fold_quotSound_find:
  CL_Env_findQ <|consts := CL_quotAt CL_QuotKind_sound cv :: env.consts;
                  tables := env.tables|> CL_quotSoundName =
  SOME (CL_quotAt CL_QuotKind_sound cv)
Proof
  `CL_ConstantInfo_name (CL_quotAt CL_QuotKind_sound cv) = CL_quotSoundName` by
    (simp [CL_quotAt_def, CL_Verify_atLps_name] >>
     simp [CL_quotPin_def, CL_BasisKind_decls_def, CL_quotBasis_def,
           CL_QuotKind_slot_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
           EL_CONS, CL_quotSoundA_def, CL_ConstantInfo_name_def,
           CL_ConstantInfo_toConstantVal_def]) >>
  simp [CL_Env_findQ_def, FIND_thm]
QED

Theorem fold_quotSound_prf:
  CL_Model_EnvModel L env m /\ CL_SetTheory L /\
  CL_Env_findQ env CL_quotSoundName = SOME ci ==>
  m CL_quotSoundName = (\psi. CL_Term_Term_prf)
Proof
  strip_tac >> simp [FUN_EQ_THM] >> gen_tac >>
  drule_then (fn th => drule_then (fn th' => drule_then mp_tac th') th)
    CL_Model_EnvModel_acval_pinned_free >>
  simp [CL_reservedBasisNames_def] >> disch_then irule >> gen_tac >> EVAL_TAC
QED

(* Lean: ConLeche.Model.axiomStepPB_of  Model_Fold.lean:69 *)
Theorem CL_Model_axiomStepPB_of:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_Model_AxiomStepPB L
Proof
  rw [CL_Model_AxiomStepPB_def, CL_Semantics_DeclAxiomRun_def] >-
   (`CL_Model_CoverStep L env mp env2` by
      metis_tac [CL_Model_declQuotPB_at] >>
    qpat_x_assum `CL_Model_CoverStep _ _ _ _`
      (qx_choose_then `mout` strip_assume_tac o
       REWRITE_RULE [CL_Model_CoverStep_def, CL_Model_CoverTo_def]) >>
    qpat_x_assum `CL_Semantics_DeclQuotRun _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [CL_Semantics_DeclQuotRun_def]) >>
    gvs [] >> REWRITE_TAC [CL_Model_CoverStepLeaf_def] >>
    qexists_tac `mout` >> simp [] >>
    metis_tac [fold_quotSound_prf, fold_quotSound_find]) >>
  FIRST
   [qpat_assum `CL_stdAxiomOk _ _` (K ALL_TAC) >>
    irule fold_coverStepLeaf_weaken >>
    qexists_tac `CL_Model_SemPropType L (FST mp) env cv.type` >> simp [] >>
    metis_tac [CL_Model_axiomStd],
    qpat_assum `CL_trustCompilerOk _ _` (K ALL_TAC) >>
    irule fold_coverStepLeaf_weaken >>
    qexists_tac `CL_Model_SemPropType L (FST mp) env cv.type` >> simp [] >>
    metis_tac [CL_Model_axiomTrustCompiler],
    qpat_assum `CL_ofReduceAxOk _ _` (K ALL_TAC) >>
    irule fold_coverStepLeaf_weaken >>
    qexists_tac `CL_Model_SemPropType L (FST mp) env cv.type` >> simp [] >>
    metis_tac [CL_Model_axiomOfReduce],
    irule fold_coverStepLeaf_false >> simp [] >> metis_tac [CL_Model_axiomSkip]]
QED

(* Lean: ConLeche.Model.CoveredRel  Model_Fold.lean:109 *)
Definition CL_Model_CoveredRel_def:
  (CL_Model_CoveredRel : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Env -> ((CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (env':CL_Env)
    (P:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool) <=>
    ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
      (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mp' n = FST mp n) /\
      CL_Model_LfpCover L env' (SND mp') [] /\
      P (FST mp')
End

(* Lean: ConLeche.Model.CoverTo.covered  Model_Fold.lean:117 *)
Theorem CL_Model_CoverTo_covered:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_CoverStep L env mp env' ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_CoveredRel L env mp env' (\(x:CL_Name -> (CL_Name -> num) -> CL_Term_Term). T))
Proof
  rw [CL_Model_CoverStep_def, CL_Model_CoverTo_def, CL_Model_CoveredRel_def,
      CL_Model_CoverRel_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CoverStepLeaf.covered  Model_Fold.lean:123 *)
Theorem CL_Model_CoverStepLeaf_covered:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(n:CL_Name) (P:bool).
          CL_Model_CoverStepLeaf L env mp env' n P ==>
          CL_Model_LfpCover L env (SND mp) [] ==>
          CL_Model_CoveredRel L env mp env'
            (\(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
               P ==> acval n = (\(x:CL_Name -> num). CL_Term_Term_prf))))
Proof
  rw [CL_Model_CoverStepLeaf_def, CL_Model_CoveredRel_def,
      CL_Model_CoverRel_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelOk  Model_Fold.lean:129 *)
Definition CL_Model_EnvModelOk_def:
  (CL_Model_EnvModelOk : 'V CL_SetTheory_ops -> CL_Env -> bool) (L:'V CL_SetTheory_ops) (env:CL_Env) <=>
    (?(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       (CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)) /\
       CL_Model_LfpCover L env (SND mp) []) /\
    CL_Model_NatFacts env
End

(* Lean: ConLeche.Model.EnvModelOk.nonempty  Model_Fold.lean:134 *)
Theorem CL_Model_EnvModelOk_nonempty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env).
       CL_Model_EnvModelOk L env ==>
       (?(x:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env (FST x) /\ CL_Model_EnvModelM L env (FST x) (SND x)) /\ T))
Proof
  rw [CL_Model_EnvModelOk_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelOk.empty  Model_Fold.lean:139 *)
Theorem CL_Model_EnvModelOk_empty:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_Model_EnvModelOk L CL_Env_empty
Proof
  gen_tac >> disch_tac >> REWRITE_TAC [CL_Model_EnvModelOk_def] >> conj_tac >-
  (qexists_tac `CL_Model_EnvModelM_empty L` >>
  simp [CL_Model_lfpCover_empty] >>
  simp [CL_Model_EnvModelM_empty_def, CL_Model_EnvModel_empty_def,
        CL_Model_EnvModel_def, CL_Model_EnvModelM_def, CL_Env_empty_def,
        CL_EnvWF_def, CL_Verify_BasisPinnedTT_def, CL_ProjOkT_def,
        CL_RecCtorsStored_def, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_WellDenoted_def,
        CL_Model_AcvalDefnInst_def, CL_Model_NatHeads_def,
        CL_Model_NatOps_def, CL_Model_DivMod_def, CL_Model_EqLaw_def,
        CL_Model_RecRules_def, CL_Model_ReduceOps_def, CL_Model_TowerOk_def,
        CL_natLitSupported_def, CL_natIndOk_def, CL_Env_findProjQ_def,
        CL_Env_findTableQ_def, CL_Env_findQ_def, FIND_thm]) >>
  simp [CL_Model_NatFacts_def, CL_Env_findQ_def, CL_Env_empty_def, FIND_thm]
QED
