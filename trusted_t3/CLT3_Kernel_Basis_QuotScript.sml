Theory CLT3_Kernel_Basis_Quot
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Quot
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.quotBasis  ConLeche/Kernel/Basis/Quot.lean:117-119 *)
Definition CL_quotBasis_def:
  CL_quotBasis = [CL_quotA; CL_quotMkA; CL_quotLiftA; CL_quotIndA; CL_quotSoundA]
End
