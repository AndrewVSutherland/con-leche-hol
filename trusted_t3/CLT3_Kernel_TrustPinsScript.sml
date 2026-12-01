Theory CLT3_Kernel_TrustPins
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Builder
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.reduceBoolDeclPin  ConLeche/Kernel/TrustPins.lean:42-43 *)
Definition CL_reduceBoolDeclPin_def:
  CL_reduceBoolDeclPin =
    CL_BasisDSL_lm (CL_Str "b") (CL_BasisDSL_cnst (CL_BasisDSL_bn (CL_Str "Bool")) []) (CL_BasisDSL_bv 0)
End

(* Lean: ConLeche.reduceNatDeclPin  ConLeche/Kernel/TrustPins.lean:45-46 *)
Definition CL_reduceNatDeclPin_def:
  CL_reduceNatDeclPin =
    CL_BasisDSL_lm (CL_Str "n") (CL_BasisDSL_cnst (CL_BasisDSL_bn (CL_Str "Nat")) []) (CL_BasisDSL_bv 0)
End
