Theory CLT_Kernel_Basis_False
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.falseA  ConLeche/Kernel/Basis/False.lean:37-39 *)
Definition CL_falseA_def:
  CL_falseA =
    CL_ConstantInfo_indInfo <| name := CL_falseName ; levelParams := [] ; type := CL_BasisDSL_prop |>
      <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.falseRecA  ConLeche/Kernel/Basis/False.lean:41-48 *)
Definition CL_falseRecA_def:
  CL_falseRecA =
    CL_ConstantInfo_recInfo
      <| name := CL_Name_str CL_falseName (CL_Str "rec") ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_pi (CL_Str "motive")
                 (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_cnst CL_falseName [])
                    (CL_BasisDSL_srt CL_BasisDSL_u))
                 (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_cnst CL_falseName [])
                    (CL_Expr_app (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))) |>
      1
      1
      F
      []
End
