Theory CL3_Model_Env_EnvModelM_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Denote CL_Verify_EnvWF_1 CL_Model_Reading_Levels_2
  CLT_Kernel_Expr CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_Term_Subst CL_Model_Env_EnvModel_1 CL_Verify_Denote_Closed_1 CLT_Verify_EnvWF CLT_Verify_Level
  CLT_Verify_Denote_OpenVars CLT_SetTheory_Derive_Pt CLT_Verify_EnvPreds CLT_Semantics_WellDenoted
  CLT_Verify_Denote_VClosed CL_Verify_Denote_1 CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT3_Kernel_Env
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT3_Kernel_CoreDefs CLT3_Kernel_StdAxioms
  CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_Laws_1 CL3_Semantics_EnvFacts_1
  CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_Model_Env_EnvModel_1 CL3_Semantics_DivModEval_1
  CL3_Model_Env_EnvModelM_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.EnvModelM  Model_Env_EnvModelM.lean:227 *)
Definition CL_Model_EnvModelM_def:
  CL_Model_EnvModelM (L:'V CL_SetTheory_ops) (env:CL_Env)
    (base2:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (lfpBlocks:'V CL_Model_LfpDatum list) <=>
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       (!(psi:CL_Name -> num).
          ?(ta:CL_Term_Term).
            CL_Verify_denote base2 env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta)) /\
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       (!(psi:CL_Name -> num) (ta:CL_Term_Term).
          CL_Verify_denote base2 env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta ==>
          (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta))) /\
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       (!(psi:CL_Name -> num) (ta:CL_Term_Term).
          CL_Verify_denote base2 env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta ==>
          (!(rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho (base2 (CL_ConstantInfo_name c) psi))
               (CL_Semantics_interp L rho ta)))) /\
    CL_Model_AcvalDefnInst L env base2 /\
    (!(phi:CL_Name -> num). CL_Model_NatHeads L env base2 phi) /\
    (!(phi:CL_Name -> num). CL_Model_NatOps L env base2 phi) /\
    (!(phi:CL_Name -> num). CL_Model_DivMod L env base2 phi) /\
    CL_Model_EqLaw L env base2 /\
    (!(phi:CL_Name -> num). CL_Model_RecRules L env base2 phi) /\
    CL_Model_ReduceOps L env base2 /\
    (!(phi:CL_Name -> num). CL_Model_TowerOk L env base2 phi) /\
    (!(D:'V CL_Model_LfpDatum).
       MEM D lfpBlocks ==>
       CL_Model_LfpClause L base2 D /\
       CL_Model_LfpStored L env D /\
       CL_Model_LfpReads L base2 env D /\
       CL_Model_LfpCtorReads L base2 env D /\
       CL_Model_LfpCaps L env D)
End

(* Lean: ConLeche.Model.EnvModelM.constType  Model_Env_EnvModelM.lean:307 *)
Theorem CL_Model_EnvModelM_constType:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_Model_ConstType L env (FST m) phi)
Proof
  simp [CL_Model_ConstType_def] >> rpt strip_tac >>
  drule_then assume_tac CL_Env_findQ_mem >>
  drule_then assume_tac CL_Env_findQ_name >>
  ‘CL_ConstWF env ci’ by
    (fs [CL_Model_EnvModel_def, CL_EnvWF_def] >> metis_tac []) >>
  ‘!n psi. CL_Term_Term_Closed (FST m n psi)’ by
    fs [CL_Model_EnvModel_def] >>
  ‘!n psi k. CL_Term_Term_liftN 1 (FST m n psi) k = FST m n psi’ by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  qpat_x_assum ‘CL_Model_EnvModelM _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  qabbrev_tac ‘cv = CL_ConstantInfo_toConstantVal ci’ >>
  qabbrev_tac ‘psi = CL_Level_substFn phi cv.levelParams us’ >>
  ‘?ta. CL_Verify_denote (FST m) env psi 0 cv.type = SOME ta’ by
    metis_tac [] >>
  ‘!k. CL_Term_Term_liftN 1 ta k = ta’ by
    (fs [CL_ConstWF_def] >> metis_tac [CL_Verify_denote_liftN_eq_self]) >>
  ‘CL_Verify_denote (FST m) env psi d cv.type = SOME ta’ by
    (fs [CL_ConstWF_def] >> metis_tac [CL_Verify_denote_depth_of_closed]) >>
  qexists_tac ‘ta’ >> rpt conj_tac
  >- (qspecl_then [‘L’, ‘env’, ‘FST m’, ‘phi’, ‘cv.levelParams’, ‘us’,
                    ‘d’, ‘cv.type’] mp_tac CL_Model_denotePInstLevels >>
      simp [GSYM markerTheory.Abbrev_def])
  >- metis_tac []
  >- metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelM.toEnvFacts  Model_Env_EnvModelM.lean:342 *)
Definition CL_Model_EnvModelM_toEnvFacts_def:
  (CL_Model_EnvModelM_toEnvFacts : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) =
    FST m
End

(* Lean: ConLeche.Model.EnvModelM.empty  Model_Env_EnvModelM.lean:372 *)
Definition CL_Model_EnvModelM_empty_def:
  (CL_Model_EnvModelM_empty : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (L:'V CL_SetTheory_ops) =
    (CL_Model_EnvModel_empty L, [])
End

(* Lean: ConLeche.Model.EnvModelM.addLfp  Model_Env_EnvModelM.lean:420 *)
Definition CL_Model_EnvModelM_addLfp_def:
  (CL_Model_EnvModelM_addLfp : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_LfpDatum -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (D:'V CL_Model_LfpDatum) =
    (FST mp, D :: SND mp)
End

(* Lean: ConLeche.Model.EnvModelM.mem_addLfp  Model_Env_EnvModelM.lean:437 *)
Theorem CL_Model_EnvModelM_mem_addLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          CL_Model_LfpClause L (FST mp) D ==>
          CL_Model_LfpStored L env D ==>
          CL_Model_LfpReads L (FST mp) env D ==>
          CL_Model_LfpCtorReads L (FST mp) env D ==>
          CL_Model_LfpCaps L env D ==>
          MEM D (SND (CL_Model_EnvModelM_addLfp L env mp D))))
Proof
  simp [CL_Model_EnvModelM_addLfp_def]
QED

(* Lean: ConLeche.Model.EnvModelM.lfpClause_of_mem  Model_Env_EnvModelM.lean:440 *)
Theorem CL_Model_EnvModelM_lfpClause_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum). MEM D (SND mp) ==> CL_Model_LfpClause L (FST mp) D))
Proof
  rw [CL_Model_EnvModelM_def] >> metis_tac []
QED
