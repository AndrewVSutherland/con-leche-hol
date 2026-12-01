Theory CLT_Kernel_Basis_Eq
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eqRecMotive  ConLeche/Kernel/Basis/Eq.lean:36-40 *)
Definition CL_eqRecMotive_def:
  CL_eqRecMotive =
    CL_BasisDSL_pi (CL_Str "b") (CL_BasisDSL_bv 1)
      (CL_BasisDSL_pi (CL_Str "t")
         (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_BasisDSL_u]) (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1)
            (CL_BasisDSL_bv 0))
         (CL_BasisDSL_srt CL_BasisDSL_u1))
End

(* Lean: ConLeche.eqA  ConLeche/Kernel/Basis/Eq.lean:21-26 *)
Definition CL_eqA_def:
  CL_eqA =
    CL_ConstantInfo_indInfo
      <| name := CL_eqName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 0)
                    (CL_BasisDSL_pi (CL_Str "b") (CL_BasisDSL_bv 1) CL_BasisDSL_prop)) |>
      <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.eqReflA  ConLeche/Kernel/Basis/Eq.lean:28-34 *)
Definition CL_eqReflA_def:
  CL_eqReflA =
    CL_ConstantInfo_ctorInfo
      <| name := CL_eqReflName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 0)
                    (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_BasisDSL_u]) (CL_BasisDSL_bv 1)
                       (CL_BasisDSL_bv 0)
                       (CL_BasisDSL_bv 0))) |>
      2
      0
      CL_eqName
End

(* Lean: ConLeche.eqRecA  ConLeche/Kernel/Basis/Eq.lean:42-59 *)
Definition CL_eqRecA_def:
  CL_eqRecA =
    CL_ConstantInfo_recInfo
      <| name := CL_Name_str CL_eqName (CL_Str "rec") ;
         levelParams := [CL_BasisDSL_u1N; CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_piI (CL_Str "a") (CL_BasisDSL_bv 0)
                    (CL_BasisDSL_piI (CL_Str "motive") CL_eqRecMotive
                       (CL_BasisDSL_pi (CL_Str "refl")
                          (CL_BasisDSL_ap2 (CL_BasisDSL_bv 0) (CL_BasisDSL_bv 1)
                             (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_eqReflName [CL_BasisDSL_u])
                                (CL_BasisDSL_bv 2)
                                (CL_BasisDSL_bv 1)))
                          (CL_BasisDSL_piI (CL_Str "b") (CL_BasisDSL_bv 3)
                             (CL_BasisDSL_pi (CL_Str "t")
                                (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_BasisDSL_u])
                                   (CL_BasisDSL_bv 4)
                                   (CL_BasisDSL_bv 3)
                                   (CL_BasisDSL_bv 0))
                                (CL_BasisDSL_ap2 (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))))))) |>
      5
      4
      T
      [CL_BasisDSL_rule CL_eqReflName 0
         (CL_BasisDSL_lmI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
            (CL_BasisDSL_lm (CL_Str "a") (CL_BasisDSL_bv 0)
               (CL_BasisDSL_lm (CL_Str "motive") CL_eqRecMotive
                  (CL_BasisDSL_lm (CL_Str "refl")
                     (CL_BasisDSL_ap2 (CL_BasisDSL_bv 0) (CL_BasisDSL_bv 1)
                        (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_eqReflName [CL_BasisDSL_u]) (CL_BasisDSL_bv 2)
                           (CL_BasisDSL_bv 1)))
                     (CL_BasisDSL_bv 0)))))]
End
