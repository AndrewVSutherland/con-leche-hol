Theory CL3_Model_OfEnvModelM_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_EnvPreds CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CLT_Verify_Denote_Pinned CLT_Semantics_WellDenoted CLT_Kernel_Level CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_SetTheory_Derive_Pt CLT_Verify_Level
  CLT_Verify_Denote_OpenVars CLT_Verify_Inductives_NestedRead CLT_Model_Env_Laws CLT_Kernel_ExprOps
  CLT_Verify_EnvWF CLT_Verify_Denote CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Denotes_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_Laws_1 CL3_Verify_Close_1 CL3_Semantics_Interp_1 CL3_Model_RuleEqsSound_1 CL3_Model_RuleEqsSound_2
  CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4 CL3_Model_RuleEqsSound_5 CL3_Model_RuleEqsSound_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eq_equality_of  Model_OfEnvModelM.lean:34 *)
Theorem CL_Model_eq_equality_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(u:CL_Level) (phi:CL_Name -> num) (rho:num -> 'V) (E:'V) (A:'V) (a:'V) (b:'V).
          CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho (CL_Expr_const CL_eqName [u]) E ==>
          L.Mem A (CL_SetTheory_univ L (CL_Level_eval phi u)) ==>
          L.Mem a A ==>
          L.Mem b A ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b = CL_SetTheory_eqv L a b))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ _ _` mp_tac >>
  simp [Once CL_Denotes_cases] >> strip_tac >>
  `?p. (CL_ConstantInfo_toConstantVal ci).levelParams = [p]`
    by fs [LENGTH_EQ_1] >>
  gvs [] >>
  `CL_Model_EqLaw L env (FST m)` by fs [CL_Model_EnvModelM_def] >>
  `!(n:CL_Name) psi. CL_Term_Term_Closed (FST m n psi)`
    by fs [CL_Model_EnvModel_def] >>
  `CL_Semantics_interp L rho (FST m CL_eqName (CL_Level_substFn phi [p] [u])) =
   CL_Model_cvalOf L (FST m) CL_eqName (CL_Level_substFn phi [p] [u])`
    by metis_tac [CL_Model_interp_cvalOf] >>
  pop_assum (ONCE_REWRITE_TAC o single o GSYM) >>
  qpat_x_assum `CL_Model_EqLaw _ _ _`
    (mp_tac o Q.SPECL [`ci`, `p`] o REWRITE_RULE [CL_Model_EqLaw_def]) >>
  asm_rewrite_tac [] >>
  disch_then (qspec_then `CL_Level_substFn phi [p] [u]` (mp_tac o CONJUNCT1)) >>
  disch_then (qspecl_then [`rho`, `A`, `a`, `b`] mp_tac) >>
  simp [CL_Level_substFn_def]
QED

(* Lean: ConLeche.Model.Model.ofEnvModelM  Model_OfEnvModelM.lean:60 *)
Definition CL_Model_Model_ofEnvModelM_def:
  (CL_Model_Model_ofEnvModelM : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Name -> (CL_Name -> num) -> 'V)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) =
    CL_Model_cvalOf L (FST m)
End

(* Lean: ConLeche.Model.Model.ofEnvModelM_cval  Model_OfEnvModelM.lean:95 *)
Theorem CL_Model_Model_ofEnvModelM_cval:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_Model_Model_ofEnvModelM L env m = CL_Model_cvalOf L (FST m))
Proof
  simp [CL_Model_Model_ofEnvModelM_def]
QED
