Theory CL3_Model_Harvest_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Term_Syntax
  CLT_Verify_Denote CLT_Kernel_ExprOps CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Verify_InferLeaves
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_DeclRun_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Harvest_1 CL3_Model_Harvest_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.SemPropType  Model_Harvest.lean:147 *)
Definition CL_Model_SemPropType_def:
  (CL_Model_SemPropType : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_Expr -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (ty:CL_Expr) <=>
    !(psi:CL_Name -> num) (Ta:CL_Term_Term).
      CL_Verify_denote acval env psi 0 ty = SOME Ta ==>
      (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho Ta) (CL_SetTheory_univZero L))
End
