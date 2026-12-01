Theory CLT3_Kernel_Basis_Nat
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Nat
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natBasis  ConLeche/Kernel/Basis/Nat.lean:67-68 *)
Definition CL_natBasis_def:
  CL_natBasis = [CL_natA; CL_natZeroA; CL_natSuccA; CL_natRecA]
End
