Theory CLT_Kernel_Basis_Quot
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.quotRel  ConLeche/Kernel/Basis/Quot.lean:27-29 *)
Definition CL_quotRel_def:
  CL_quotRel = CL_BasisDSL_piA (CL_BasisDSL_bv 0) (CL_BasisDSL_piA (CL_BasisDSL_bv 1) CL_BasisDSL_prop)
End

(* Lean: ConLeche.quotLiftF  ConLeche/Kernel/Basis/Quot.lean:45-46 *)
Definition CL_quotLiftF_def:
  CL_quotLiftF = CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1)
End

(* Lean: ConLeche.quotLiftH  ConLeche/Kernel/Basis/Quot.lean:48-54 *)
Definition CL_quotLiftH_def:
  CL_quotLiftH =
    CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 3)
      (CL_BasisDSL_pi (CL_Str "b") (CL_BasisDSL_bv 4)
         (CL_BasisDSL_pi (CL_Str "a")
            (CL_BasisDSL_ap2 (CL_BasisDSL_bv 4) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))
            (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_BasisDSL_v]) (CL_BasisDSL_bv 4)
               (CL_Expr_app (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 2))
               (CL_Expr_app (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 1)))))
End

(* Lean: ConLeche.quotIndMotive  ConLeche/Kernel/Basis/Quot.lean:75-78 *)
Definition CL_quotIndMotive_def:
  CL_quotIndMotive =
    CL_BasisDSL_pi (CL_Str "a")
      (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_quotName [CL_BasisDSL_u]) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))
      CL_BasisDSL_prop
End

(* Lean: ConLeche.quotIndMk  ConLeche/Kernel/Basis/Quot.lean:80-84 *)
Definition CL_quotIndMk_def:
  CL_quotIndMk =
    CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 2)
      (CL_Expr_app (CL_BasisDSL_bv 1)
         (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_quotMkName [CL_BasisDSL_u]) (CL_BasisDSL_bv 3)
            (CL_BasisDSL_bv 2)
            (CL_BasisDSL_bv 0)))
End

(* Lean: ConLeche.quotA  ConLeche/Kernel/Basis/Quot.lean:31-35 *)
Definition CL_quotA_def:
  CL_quotA =
    CL_ConstantInfo_indInfo
      <| name := CL_quotName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_pi (CL_Str "r") CL_quotRel (CL_BasisDSL_srt CL_BasisDSL_u)) |>
      <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>
End

(* Lean: ConLeche.quotMkA  ConLeche/Kernel/Basis/Quot.lean:37-43 *)
Definition CL_quotMkA_def:
  CL_quotMkA =
    CL_ConstantInfo_ctorInfo
      <| name := CL_quotMkName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_pi (CL_Str "r") CL_quotRel
                    (CL_BasisDSL_pi (CL_Str "a") (CL_BasisDSL_bv 1)
                       (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_quotName [CL_BasisDSL_u]) (CL_BasisDSL_bv 2)
                          (CL_BasisDSL_bv 1)))) |>
      2
      1
      CL_quotName
End

(* Lean: ConLeche.quotLiftA  ConLeche/Kernel/Basis/Quot.lean:56-73 *)
Definition CL_quotLiftA_def:
  CL_quotLiftA =
    CL_ConstantInfo_recInfo
      <| name := CL_quotLiftName ;
         levelParams := [CL_BasisDSL_uN; CL_BasisDSL_vN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_piI (CL_Str "r") CL_quotRel
                    (CL_BasisDSL_piI [CL_Char_ofNat 946] (CL_BasisDSL_srt CL_BasisDSL_v)
                       (CL_BasisDSL_pi (CL_Str "f") CL_quotLiftF
                          (CL_BasisDSL_pi (CL_Str "a") CL_quotLiftH
                             (CL_BasisDSL_pi (CL_Str "a")
                                (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_quotName [CL_BasisDSL_u])
                                   (CL_BasisDSL_bv 4)
                                   (CL_BasisDSL_bv 3))
                                (CL_BasisDSL_bv 3)))))) |>
      5
      5
      F
      [CL_BasisDSL_ruleAt CL_quotMkName 1 [CL_BasisDSL_u]
         (CL_BasisDSL_lm [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
            (CL_BasisDSL_lm (CL_Str "r") CL_quotRel
               (CL_BasisDSL_lm [CL_Char_ofNat 946] (CL_BasisDSL_srt CL_BasisDSL_v)
                  (CL_BasisDSL_lm (CL_Str "f") CL_quotLiftF
                     (CL_BasisDSL_lm (CL_Str "h") CL_quotLiftH
                        (CL_BasisDSL_lm (CL_Str "a") (CL_BasisDSL_bv 4)
                           (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0))))))))]
End

(* Lean: ConLeche.quotIndA  ConLeche/Kernel/Basis/Quot.lean:86-101 *)
Definition CL_quotIndA_def:
  CL_quotIndA =
    CL_ConstantInfo_recInfo
      <| name := CL_quotIndName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_piI (CL_Str "r") CL_quotRel
                    (CL_BasisDSL_piI [CL_Char_ofNat 946] CL_quotIndMotive
                       (CL_BasisDSL_pi (CL_Str "mk") CL_quotIndMk
                          (CL_BasisDSL_pi (CL_Str "q")
                             (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_quotName [CL_BasisDSL_u])
                                (CL_BasisDSL_bv 3)
                                (CL_BasisDSL_bv 2))
                             (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0)))))) |>
      4
      4
      F
      [CL_BasisDSL_ruleAt CL_quotMkName 1 [CL_BasisDSL_u]
         (CL_BasisDSL_lm [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
            (CL_BasisDSL_lm (CL_Str "r") CL_quotRel
               (CL_BasisDSL_lm [CL_Char_ofNat 946] CL_quotIndMotive
                  (CL_BasisDSL_lm (CL_Str "mk") CL_quotIndMk
                     (CL_BasisDSL_lm (CL_Str "a") (CL_BasisDSL_bv 3)
                        (CL_Expr_app (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0)))))))]
End

(* Lean: ConLeche.quotSoundA  ConLeche/Kernel/Basis/Quot.lean:103-115 *)
Definition CL_quotSoundA_def:
  CL_quotSoundA =
    CL_ConstantInfo_axiomInfo
      <| name := CL_quotSoundName ;
         levelParams := [CL_BasisDSL_uN] ;
         type := CL_BasisDSL_piI [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u)
                 (CL_BasisDSL_piI (CL_Str "r") CL_quotRel
                    (CL_BasisDSL_piI (CL_Str "a") (CL_BasisDSL_bv 1)
                       (CL_BasisDSL_piI (CL_Str "b") (CL_BasisDSL_bv 2)
                          (CL_BasisDSL_piA
                             (CL_BasisDSL_ap2 (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))
                             (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_BasisDSL_u])
                                (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_quotName [CL_BasisDSL_u])
                                   (CL_BasisDSL_bv 4)
                                   (CL_BasisDSL_bv 3))
                                (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_quotMkName [CL_BasisDSL_u])
                                   (CL_BasisDSL_bv 4)
                                   (CL_BasisDSL_bv 3)
                                   (CL_BasisDSL_bv 2))
                                (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_quotMkName [CL_BasisDSL_u])
                                   (CL_BasisDSL_bv 4)
                                   (CL_BasisDSL_bv 3)
                                   (CL_BasisDSL_bv 1))))))) |>
End
