Theory CL3_Model_Inductives_NestedRecRest_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_Inductives_NestedRead CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF CLT_Kernel_Level
  CLT_Prelude CLT_Verify_Denote CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_NestedRecRest_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.recStageG_nodup  Model_Inductives_NestedRecRest.lean:83 *)
Theorem CL_recStageG_nodup:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    ALL_DISTINCT (CL_BlockShape_memberNames p) ==>
    ALL_DISTINCT
      (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs)
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_recStageG_recNames) >>
  disch_tac >>
  qmatch_goalsub_abbrev_tac `ALL_DISTINCT names` >>
  `names = MAP (\(x:CL_RecShape). x.cvR.name) p.recs` by
    (unabbrev_all_tac >> rw [Once LIST_EQ_REWRITE, EL_MAP] >>
     first_x_assum (qspec_then `x` mp_tac) >>
     simp [oEL_THM]) >>
  pop_assum SUBST1_TAC >> metis_tac [CL_RecPinsF_nodup]
QED

Theorem nestedRecRest_find_mem[local]:
  !xs P a. FIND P xs = SOME a ==> MEM a xs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.tgtRecCtor_seam_of_find  Model_Inductives_NestedRecRest.lean:132 *)
Theorem CL_Model_tgtRecCtor_seam_of_find:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (?(iT:CL_Name).
                   CL_Env_findQ envC (FST ctor).name =
                     SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (?(iT:CL_Name).
                   CL_Env_findQ envC (FST ctor).name =
                     SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT) /\
                   CL_Verify_ConstsBound envC (FST ctor).type /\
                   (!(psi:CL_Name -> num).
                      CL_Verify_denote (FST mpC) envC psi 0 (FST ctor).type =
                        SOME (CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psi)))))))
Proof
  rpt strip_tac >>
  first_x_assum (qspecl_then [`j`, `r`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`i`, `ctor`] mp_tac) >>
  impl_tac >- simp [] >>
  strip_tac >>
  qexists_tac `iT` >> simp [] >>
  qmatch_asmsub_abbrev_tac `CL_Env_findQ envC _ = SOME ci` >>
  `MEM ci envC.consts` by
    (irule nestedRecRest_find_mem >>
     qexists_tac `\x. CL_ConstantInfo_name x = (FST ctor).name` >>
     fs [CL_Env_findQ_def]) >>
  `CL_EnvWF envC` by fs [CL_Model_EnvModel_def] >>
  `(CL_ConstantInfo_toConstantVal ci).type = (FST ctor).type` by
    simp [Abbr `ci`, CL_ConstantInfo_toConstantVal_def] >>
  conj_tac
  >- (drule_all CL_Verify_envWF_constsBound >> simp []) >>
  gen_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (mp_tac o CONJUNCT1 o MATCH_MP (iffLR CL_Model_EnvModelM_def)) >>
  disch_then (qspec_then `ci` mp_tac) >> simp [] >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  simp [CL_Model_blockRecCtorTy_def, CL_List_getD_def, CL_Option_getD_def]
QED
