Theory CLT3_Kernel_Basis_Empty
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Empty
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.emptyBasis  ConLeche/Kernel/Basis/Empty.lean:34-35 *)
Definition CL_emptyBasis_def:
  CL_emptyBasis = [CL_emptyA; CL_emptyRecA]
End
