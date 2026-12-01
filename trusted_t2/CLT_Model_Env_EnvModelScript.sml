Theory CLT_Model_Env_EnvModel
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Name CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.EnvModel  ConLeche/Model/Env/EnvModel.lean:30-60 *)
Definition CL_Model_EnvModel_def:
  CL_Model_EnvModel L env acval <=>
    CL_EnvWF env /\
    (!n psi. CL_Term_Term_Closed (acval n psi)) /\
    CL_Verify_BasisPinnedTT env acval /\
    CL_ProjOkT env /\
    CL_RecCtorsStored env /\
    (!n ci.
       CL_Env_findQ env n = SOME ci ==>
       (!psi1 psi2.
          (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
          acval n psi1 = acval n psi2)) /\
    (!n psi rho. CL_Semantics_WellDenoted L rho (acval n psi))
End
