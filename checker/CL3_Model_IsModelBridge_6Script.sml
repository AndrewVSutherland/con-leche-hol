Theory CL3_Model_IsModelBridge_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name CLT_Kernel_Level
  CLT_SetTheory_Derive_Univ CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IsModelBridge_1
  CL3_Model_IsModelBridge_2 CL3_Model_IsModelBridge_3 CL3_Model_IsModelBridge_4 CL3_Model_IsModelBridge_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eqReads_envModelM  Model_IsModelBridge.lean:303 *)
Theorem CL_eqReads_envModelM:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_EqReads L (CL_posModel L (CL_Model_cvalOf L (FST m)) env))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rw [CL_EqReads_def] >>
  qspecl_then [`L`] mp_tac CL_eval_eq >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qspecl_then
    [`\_. k`, `CL_rho0 L`, `CL_Level_param CL_Name_anonymous`, `TT`, `L1`, `R`] mp_tac) >>
  simp [CL_Expr_eval_def, CL_Level_eval_def]
QED
