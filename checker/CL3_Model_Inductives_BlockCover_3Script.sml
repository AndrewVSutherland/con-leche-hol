Theory CL3_Model_Inductives_BlockCover_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_Positivity CL_Kernel_Name_1 CLT_Verify_Denote
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3
  CL3_Verify_Denote_EnvExtend_4 CL3_Verify_Denote_EnvExtend_5 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_AcvalCongr_1
  CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2 CL3_Model_Inductives_BlockCover_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockCover_find_append:
  !P xs ys. FIND P (xs ++ ys) =
    case FIND P xs of NONE => FIND P ys | SOME x => SOME x
Proof
  gen_tac >> Induct >> simp [FIND_thm] >> rw []
QED

Theorem blockCover_find_some:
  !P xs x. FIND P xs = SOME x ==> MEM x xs /\ P x
Proof
  gen_tac >> Induct >- simp [FIND_thm] >>
  gen_tac >> Cases_on `P h` >> simp [FIND_thm] >> metis_tac []
QED

(* Lean: ConLeche.Model.lfpCover_append  Model_Inductives_BlockCover.lean:56 *)
Theorem CL_Model_lfpCover_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (new:CL_ConstantInfo list) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(mpX:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env' (FST mpX) /\ CL_Model_EnvModelM L env' (FST mpX) (SND mpX) ==>
          (!(ex:CL_Name list) (ex':CL_Name list).
             env'.consts = new ++ env.consts ==>
             env'.tables = env.tables ==>
             (!(n:CL_Name) (ci:CL_ConstantInfo).
                CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci) ==>
             (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mpX n = FST mp n) ==>
             (!(n:CL_Name). MEM n ex ==> MEM n ex') ==>
             (!(n:CL_Name). MEM n ex' ==> MEM n ex \/ CL_Env_findQ env n = NONE) ==>
             (!(c:CL_ConstantInfo).
                MEM c new ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   c = CL_ConstantInfo_indInfo cv caps ==> MEM (CL_ConstantInfo_name c) ex')) ==>
             (!(c:CL_ConstantInfo).
                MEM c new ==>
                (!(CC:CL_Name).
                   IS_SOME (CL_Model_ctorEntry CC c) ==>
                   MEM CC ex \/
                   CL_Env_findQ env CC = NONE \/
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv caps) /\ caps.all = []))) ==>
             (?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L env' (FST mk) /\ CL_Model_EnvModelM L env' (FST mk) (SND mk)) /\
                FST mk = FST mpX /\
                SND mk = SND mp /\
                (CL_Model_LfpCover L env (SND mp) ex ==> CL_Model_LfpCover L env' (SND mk) ex')))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `CL_Verify_FindPreserved env env'` by simp [CL_Verify_FindPreserved_def] >>
  `CL_Verify_LitGuardsMono env env'` by
    (simp [CL_Verify_LitGuardsMono_def] >>
     metis_tac [CL_Model_natLitSupported_mono_of_keep,
                CL_Model_strLitSupported_mono_of_keep]) >>
  `!psi d e ta. CL_Verify_ConstsBound env e ==>
       CL_Verify_denote (FST mp) env psi d e = SOME ta ==>
       CL_Verify_denote (FST mpX) env' psi d e = SOME ta` by
    (rpt strip_tac >>
     `CL_Verify_denote (FST mpX) env psi d e = SOME ta` by
       metis_tac [CL_Verify_denote_acval_congr] >>
     irule CL_Verify_denote_envExtend_mono >>
     qexists_tac `env` >> simp [] >>
     metis_tac [CL_Verify_findProjQ_mono_of_tables]) >>
  `!D. MEM D (SND mp) ==>
       CL_Model_LfpClause L (FST mpX) D /\
       CL_Model_LfpStored L env' D /\
       CL_Model_LfpReads L (FST mpX) env' D /\
       CL_Model_LfpCtorReads L (FST mpX) env' D /\
       CL_Model_LfpCaps L env' D` by
    (qspec_then `L` mp_tac CL_Model_EnvModelM_lfp_ok_transport >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`env`,`mp`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`env'`,`FST mpX`] mp_tac) >>
     impl_tac >- metis_tac [] >>
     impl_tac >- metis_tac [optionTheory.IS_SOME_DEF] >>
     impl_tac >- simp [] >> simp []) >>
  `CL_Model_EnvModelM L env' (FST mpX) (SND mp)` by
    (qpat_x_assum `CL_Model_EnvModelM L env' (FST mpX) (SND mpX)`
       (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     PURE_REWRITE_TAC [CL_Model_EnvModelM_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!n. CL_Env_findQ env' n =
       case FIND (\x. CL_ConstantInfo_name x = n) new of
         NONE => CL_Env_findQ env n | SOME c => SOME c` by
    simp [CL_Env_findQ_def,blockCover_find_append] >>
  qexists_tac `(FST mpX,SND mp)` >> simp [] >> disch_tac >>
  qspecl_then [`L`] mp_tac CL_Model_LfpCover_ext >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`env`,`env'`,`mp`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then `(FST mpX,SND mp)` mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`ex`,`ex'`] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- simp [] >>
  impl_tac >- simp [] >>
  impl_tac
  >- (rpt gen_tac >> rpt disch_tac >>
      Cases_on `FIND (\x. CL_ConstantInfo_name x = n) new` >> gvs []
      >- metis_tac [] >>
      drule blockCover_find_some >> simp [] >> metis_tac []) >>
  impl_tac >- simp [] >>
  impl_tac
  >- (rpt strip_tac >>
      qspecl_then [`env`,`env'`,`CC`] mp_tac CL_Model_nestContainer_congr >>
      impl_tac
      >- (Cases_on `CL_Env_findQ env CC` >> gvs [] >> metis_tac []) >>
      impl_tac >- (gen_tac >> simp [CL_Model_ctorLook_def] >>
        Cases_on `CL_Env_findQ env n` >> gvs []
        >- (Cases_on `FIND (\x. CL_ConstantInfo_name x = n) new` >> gvs [] >>
            drule blockCover_find_some >> simp [] >> strip_tac >>
            Cases_on `CL_Model_ctorEntry CC x` >> gvs [] >>
            metis_tac [optionTheory.IS_SOME_DEF]) >>
        metis_tac []) >> simp []) >>
  simp []
QED
