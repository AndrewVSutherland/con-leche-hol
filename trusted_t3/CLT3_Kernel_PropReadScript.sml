Theory CLT3_Kernel_PropRead
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_PropRead CLT_Kernel_PropWhen
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.notProofFast  ConLeche/Kernel/PropRead.lean:202-208 *)
Definition CL_notProofFast_def:
  CL_notProofFast findQ (findTableQ:CL_Name -> CL_ProjTable option) a <=>
    case CL_proofPW findQ findTableQ a of SOME pw => ~CL_PropWhen_isProp pw | NONE => F
End
