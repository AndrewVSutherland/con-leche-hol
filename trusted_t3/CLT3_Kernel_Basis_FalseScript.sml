Theory CLT3_Kernel_Basis_False
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_False
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.falseBasis  ConLeche/Kernel/Basis/False.lean:50-51 *)
Definition CL_falseBasis_def:
  CL_falseBasis = [CL_falseA; CL_falseRecA]
End
