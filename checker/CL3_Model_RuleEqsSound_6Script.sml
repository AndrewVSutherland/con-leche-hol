Theory CL3_Model_RuleEqsSound_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_SetTheory_Derive_Pt CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Kernel_Level CLT_Model_Env_Laws CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_Level CL3_Model_Denotes_1
  CL3_Model_Denotes_2 CL3_SetTheory_Derive_Pt_1 CL3_Denotes_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4 CL3_Model_RuleEqsSound_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ruleEqsHold_denotes_app_inv:
  CL_Denotes L cval env phi rho (CL_Expr_app f a) y ==>
  ?Fv Av. CL_Denotes L cval env phi rho f Fv /\
          CL_Denotes L cval env phi rho a Av /\
          y = CL_SetTheory_app L Fv Av
Proof
  simp [Once CL_Denotes_cases] >> metis_tac []
QED

(* Lean: ConLeche.Model.ruleEqsHold_of  Model_RuleEqsSound.lean:1634 *)
Theorem CL_Model_ruleEqsHold_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          (!(rl:CL_RecRule). MEM rl rules ==> CL_Model_RecRuleFit L env (FST m) phi cv mI rP rl)) ==>
       (!(u:CL_Level) (phi:CL_Name -> num) (rho:num -> 'V) (E:'V) (A:'V) (a:'V) (b:'V).
          CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho (CL_Expr_const CL_eqName [u]) E ==>
          L.Mem A (CL_SetTheory_univ L (CL_Level_eval phi u)) ==>
          L.Mem a A ==>
          L.Mem b A ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b = CL_SetTheory_eqv L a b) ==>
       CL_RuleEqsHold L (CL_Model_cvalOf L (FST m)) env)
Proof
  rw [CL_RuleEqsHold_def] >>
  drule_all CL_Model_ruleEq_sides >> strip_tac >> gvs [] >>
  qexists_tac ‘CL_SetTheory_pt L’ >>
  drule_then (qspecl_then [‘CL_Model_cvalOf L (FST m)’, ‘env’, ‘phi’, ‘ds’, ‘rho’,
      ‘CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs’,
      ‘P’] mp_tac) CL_Model_tele_inhabited_of >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >>
      qpat_x_assum ‘CL_Denotes _ _ _ _ _ (CL_Expr_app _ _) _’
        (mp_tac o MATCH_MP ruleEqsHold_denotes_app_inv) >> strip_tac >>
      qpat_x_assum ‘CL_Denotes _ _ _ _ _ (CL_Expr_app _ _) _’
        (mp_tac o MATCH_MP ruleEqsHold_denotes_app_inv) >> strip_tac >>
      qpat_x_assum ‘CL_Denotes _ _ _ _ _ (CL_Expr_app _ _) _’
        (mp_tac o MATCH_MP ruleEqsHold_denotes_app_inv) >> strip_tac >>
      gvs [] >>
      metis_tac [CL_SetTheory_eqv_mem_univZero, CL_SetTheory_pt_mem_eqv_self]) >>
  simp []
QED
