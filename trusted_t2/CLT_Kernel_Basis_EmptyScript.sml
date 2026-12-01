Theory CLT_Kernel_Basis_Empty
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.emptyA  ConLeche/Kernel/Basis/Empty.lean:21-23 *)
Definition CL_emptyA_def:
  CL_emptyA =
    CL_ConstantInfo_indInfo <| name := CL_emptyName ; levelParams := [] ; type := CL_BasisDSL_type1 |>
      <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.emptyRecA  ConLeche/Kernel/Basis/Empty.lean:25-32 *)
Definition CL_emptyRecA_def:
  CL_emptyRecA =
    CL_ConstantInfo_recInfo
      <| name := CL_Name_str CL_emptyName (CL_Str "rec") ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_pi (CL_Str "motive")
                 (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_cnst CL_emptyName [])
                    (CL_BasisDSL_srt CL_BasisDSL_u))
                 (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_cnst CL_emptyName [])
                    (CL_Expr_app (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))) |>
      1
      1
      F
      []
End
