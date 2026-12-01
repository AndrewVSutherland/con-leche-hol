Theory CL3_Model_BasisAtBlock_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3 CL3_Model_BasisRename_4
  CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisAtBlock_1
  CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5
  CL3_Model_BasisAtBlock_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CoverRel.ren  Model_BasisAtBlock.lean:848 *)
Theorem CL_Model_CoverRel_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(kappa:bool) (L0:CL_ConstantInfo list) (E:CL_Env) (env:CL_Env) (env':CL_Env) (m0:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L E (FST m0) /\ CL_Model_EnvModelM L E (FST m0) (SND m0) ==>
       (!(m1:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST m1) /\ CL_Model_EnvModelM L env (FST m1) (SND m1) ==>
          (!(m':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L env' (FST m') /\ CL_Model_EnvModelM L env' (FST m') (SND m') ==>
             CL_Model_CoverRel L E env (FST m0) (FST m1) ==>
             CL_Model_RenRel kappa L0 E env env' ==>
             FST m' = CL_Model_renAcval (FST m1) env env' ==>
             CL_Model_CoverRel L E env' (FST m0) (FST m'))))
Proof
  rpt (GEN_TAC ORELSE DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
               ORELSE DISCH_TAC) >>
  qpat_x_assum `CL_Model_CoverRel _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CoverRel_def]) >>
  qpat_x_assum `CL_Model_RenRel _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_RenRel_def]) >>
  qpat_x_assum `FST m' = _` SUBST1_TAC >>
  REWRITE_TAC [CL_Model_CoverRel_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      `IS_SOME (CL_Env_findQ E n)` by simp [] >>
      qpat_x_assum `!n. IS_SOME (CL_Env_findQ E n) ==> _ /\ _`
        (qspec_then `n` (drule_then (ASSUME_TAC o CONJUNCT2))) >>
      simp [])
  >- (rpt strip_tac >>
      qpat_x_assum `!n. IS_SOME (CL_Env_findQ E n) ==> _ /\ _`
        (qspec_then `n` (drule_then strip_assume_tac)) >>
      `CL_Env_findQ env' n = CL_Env_findQ env n` by simp [] >>
      simp [CL_Model_renAcval_same] >>
      first_x_assum irule >> simp [])
  >- (rpt strip_tac >>
      qpat_x_assum `CL_Model_EnvModel L env (FST m1)` (fn hm =>
        qpat_x_assum `CL_Verify_RenEnv env env'` (fn hr =>
          let
            val params = List.nth (CONJUNCTS (REWRITE_RULE [CL_Model_EnvModel_def] hm), 5)
            val copy = MATCH_MP CL_Verify_RenEnv_copy hr
            val denote = MATCH_MP (MATCH_MP CL_Model_denote_ren copy) params
          in
            REWRITE_TAC [denote]
          end)) >>
      first_x_assum irule >> simp [])
QED
