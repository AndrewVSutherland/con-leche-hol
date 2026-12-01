Theory CL3_Model_RecRulesCons_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_Laws CLT_Verify_Denote_OpenVars CLT_Verify_EnvWF
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Verify_Inductives_NestedRead CLT_Kernel_CoreDefs CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Env_Laws_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.constsBound_instType  Model_RecRulesCons.lean:56 *)
Theorem CL_Model_constsBound_instType:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       (!(us:CL_Level list).
          CL_Verify_ConstsBound env
            (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams us
               (CL_ConstantInfo_toConstantVal c).type)))
Proof
  rpt strip_tac >> irule CL_Verify_constsBound_of_constsResolve >>
  simp [CL_Expr_constsResolve_instantiateLevelParams] >>
  fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.constsBound_openRev  Model_RecRulesCons.lean:69 *)
Theorem CL_Model_constsBound_openRev:
  !(env0:CL_Env) (e:CL_Expr).
    CL_Verify_ConstsBound env0 e ==>
    (!(d:num) (n:num). CL_Verify_ConstsBound env0 (CL_Verify_openRev d n e))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >>
  simp [CL_Verify_openRev_def] >>
  irule CL_Verify_ConstsBound_instantiate1 >> simp [CL_Verify_ConstsBound_def]
QED

(* Lean: ConLeche.Model.ctorFamily_of_agree  Model_RecRulesCons.lean:82 *)
Theorem CL_Model_ctorFamily_of_agree:
  !(env:CL_Env) (env':CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> CL_Env_findQ env' n = CL_Env_findQ env n) ==>
    (!(cvj:CL_ConstantVal).
       (!(TT:CL_Name) (us:CL_Level list).
          CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us ==>
          IS_SOME (CL_Env_findQ env TT)) ==>
       CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj)
Proof
  rpt strip_tac >> irule CL_Model_ctorFamily_congr >> metis_tac []
QED
