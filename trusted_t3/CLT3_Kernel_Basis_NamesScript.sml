Theory CLT3_Kernel_Basis_Names
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.sorryAxName  ConLeche/Kernel/Basis/Names.lean:117-118 *)
Definition CL_sorryAxName_def:
  CL_sorryAxName = CL_Name_str CL_Name_anonymous (CL_Str "sorryAx")
End

(* Lean: ConLeche.sorryAxNameAt  ConLeche/Kernel/Basis/Names.lean:120-122 *)
Definition CL_sorryAxNameAt_def:
  CL_sorryAxNameAt n <=> n = CL_sorryAxName
End
