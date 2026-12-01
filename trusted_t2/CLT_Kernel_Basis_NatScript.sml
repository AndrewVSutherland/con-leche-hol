Theory CLT_Kernel_Basis_Nat
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natT  ConLeche/Kernel/Basis/Nat.lean:21-22 *)
Definition CL_natT_def:
  CL_natT = CL_BasisDSL_cnst CL_natName []
End

(* Lean: ConLeche.natRecMotive  ConLeche/Kernel/Basis/Nat.lean:36-37 *)
Definition CL_natRecMotive_def:
  CL_natRecMotive = CL_BasisDSL_pi (CL_Str "t") CL_natT (CL_BasisDSL_srt CL_BasisDSL_u)
End

(* Lean: ConLeche.natRecSucc  ConLeche/Kernel/Basis/Nat.lean:39-44 *)
Definition CL_natRecSucc_def:
  CL_natRecSucc =
    CL_BasisDSL_pi (CL_Str "n") CL_natT
      (CL_BasisDSL_pi (CL_Str "n_ih") (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0))
         (CL_Expr_app (CL_BasisDSL_bv 3)
            (CL_Expr_app (CL_BasisDSL_cnst CL_natSuccName []) (CL_BasisDSL_bv 1))))
End

(* Lean: ConLeche.natA  ConLeche/Kernel/Basis/Nat.lean:24-26 *)
Definition CL_natA_def:
  CL_natA =
    CL_ConstantInfo_indInfo <| name := CL_natName ; levelParams := [] ; type := CL_BasisDSL_type1 |>
      <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.natZeroA  ConLeche/Kernel/Basis/Nat.lean:28-30 *)
Definition CL_natZeroA_def:
  CL_natZeroA =
    CL_ConstantInfo_ctorInfo <| name := CL_natZeroName ; levelParams := [] ; type := CL_natT |> 0 0
      CL_natName
End

(* Lean: ConLeche.natSuccA  ConLeche/Kernel/Basis/Nat.lean:32-34 *)
Definition CL_natSuccA_def:
  CL_natSuccA =
    CL_ConstantInfo_ctorInfo
      <| name := CL_natSuccName ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "n") CL_natT CL_natT |>
      0
      1
      CL_natName
End

(* Lean: ConLeche.natRecA  ConLeche/Kernel/Basis/Nat.lean:46-65 *)
Definition CL_natRecA_def:
  CL_natRecA =
    CL_ConstantInfo_recInfo
      <| name := CL_Name_str CL_natName (CL_Str "rec") ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI (CL_Str "motive") CL_natRecMotive
                 (CL_BasisDSL_pi (CL_Str "zero")
                    (CL_Expr_app (CL_BasisDSL_bv 0) (CL_BasisDSL_cnst CL_natZeroName []))
                    (CL_BasisDSL_pi (CL_Str "succ") CL_natRecSucc
                       (CL_BasisDSL_pi (CL_Str "t") CL_natT
                          (CL_Expr_app (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 0))))) |>
      3
      3
      F
      [CL_BasisDSL_rule CL_natZeroName 0
         (CL_BasisDSL_lm (CL_Str "motive") CL_natRecMotive
            (CL_BasisDSL_lm (CL_Str "zero")
               (CL_Expr_app (CL_BasisDSL_bv 0) (CL_BasisDSL_cnst CL_natZeroName []))
               (CL_BasisDSL_lm (CL_Str "succ") CL_natRecSucc (CL_BasisDSL_bv 1))));
       CL_BasisDSL_rule CL_natSuccName 1
         (CL_BasisDSL_lm (CL_Str "motive") CL_natRecMotive
            (CL_BasisDSL_lm (CL_Str "zero")
               (CL_Expr_app (CL_BasisDSL_bv 0) (CL_BasisDSL_cnst CL_natZeroName []))
               (CL_BasisDSL_lm (CL_Str "succ") CL_natRecSucc
                  (CL_BasisDSL_lm (CL_Str "n") CL_natT
                     (CL_BasisDSL_ap2 (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0)
                        (CL_BasisDSL_ap4
                           (CL_BasisDSL_cnst (CL_Name_str CL_natName (CL_Str "rec")) [CL_BasisDSL_u])
                           (CL_BasisDSL_bv 3)
                           (CL_BasisDSL_bv 2)
                           (CL_BasisDSL_bv 1)
                           (CL_BasisDSL_bv 0)))))))]
End
