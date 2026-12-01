Theory CL3_Model_ClaimsIO_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Rules_IORel
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_InferLeaves CLT_Verify_Shift CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CLT3_Kernel_Error CL3_Kernel_CoreIO_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.InferClaimIO  Model_ClaimsIO.lean:70 *)
Definition CL_Model_InferClaimIO_def:
  (CL_Model_InferClaimIO : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr) (Deltaa:CL_Term_Term list).
      CL_inferTypeCoreIO CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      (!(ea:CL_Term_Term) (ta:CL_Term_Term).
         CL_Model_CtxOk L env m phi d Deltaa e ==>
         CL_Verify_denote m env phi d e = SOME ea ==>
         CL_Verify_denote m env phi d t = SOME ta ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ea) ==>
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Model_Rules_IORel L env m phi d t rho (CL_Semantics_interp L rho ea)))
End
