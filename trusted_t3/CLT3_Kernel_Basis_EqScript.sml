Theory CLT3_Kernel_Basis_Eq
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Eq
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eqBasis  ConLeche/Kernel/Basis/Eq.lean:61-62 *)
Definition CL_eqBasis_def:
  CL_eqBasis = [CL_eqA; CL_eqReflA; CL_eqRecA]
End
