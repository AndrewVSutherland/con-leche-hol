Theory CLT3_Kernel_Basis_And
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.andIntroRaw  ConLeche/Kernel/Basis/And.lean:50-58 *)
Definition CL_andIntroRaw_def:
  CL_andIntroRaw =
    CL_ConstantInfo_ctorInfo
      (<| name := CL_andIntroName ; levelParams := [] ; type := CL_BasisDSL_piI (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_piI (CL_Str "b") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "left") (CL_BasisDSL_bv 1) (CL_BasisDSL_pi (CL_Str "right") (CL_BasisDSL_bv 1) (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_andName []) (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 2))))) |> : CL_ConstantVal)
      2
      2
      CL_andName
End

(* Lean: ConLeche.andRaw  ConLeche/Kernel/Basis/And.lean:45-48 *)
Definition CL_andRaw_def:
  CL_andRaw =
    CL_ConstantInfo_indInfo
      (<| name := CL_andName ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "b") CL_BasisDSL_prop CL_BasisDSL_prop) |> : CL_ConstantVal)
      (<| eta := F ; all := [CL_andName] ; nparams := 2 ; nIdx := 0 ; ctors := [CL_andIntroName] ; neverZero := F |> : CL_IndCaps)
End

(* Lean: ConLeche.andRecMinor  ConLeche/Kernel/Basis/And.lean:65-71 *)
Definition CL_andRecMinor_def:
  CL_andRecMinor =
    CL_BasisDSL_pi (CL_Str "left") (CL_BasisDSL_bv 2)
      (CL_BasisDSL_pi (CL_Str "right") (CL_BasisDSL_bv 2)
         (CL_Expr_app (CL_BasisDSL_bv 2)
            (CL_BasisDSL_ap4 (CL_BasisDSL_cnst CL_andIntroName []) (CL_BasisDSL_bv 4) (CL_BasisDSL_bv 3)
               (CL_BasisDSL_bv 1)
               (CL_BasisDSL_bv 0))))
End

(* Lean: ConLeche.andRecMotive  ConLeche/Kernel/Basis/And.lean:60-63 *)
Definition CL_andRecMotive_def:
  CL_andRecMotive =
    CL_BasisDSL_pi (CL_Str "t")
      (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_andName []) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))
      (CL_BasisDSL_srt CL_BasisDSL_u)
End

(* Lean: ConLeche.andRecName  ConLeche/Kernel/Basis/And.lean:42-43 *)
Definition CL_andRecName_def:
  CL_andRecName = CL_Name_str CL_andName (CL_Str "rec")
End

(* Lean: ConLeche.andRecRaw  ConLeche/Kernel/Basis/And.lean:73-92 *)
Definition CL_andRecRaw_def:
  CL_andRecRaw =
    CL_ConstantInfo_recInfo
      (<| name := CL_andRecName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_piI (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_piI (CL_Str "b") CL_BasisDSL_prop (CL_BasisDSL_piI (CL_Str "motive") CL_andRecMotive (CL_BasisDSL_pi (CL_Str "intro") CL_andRecMinor (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_andName []) (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 2)) (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0)))))) |> : CL_ConstantVal)
      4
      4
      F
      [CL_BasisDSL_rule CL_andIntroName 2
         (CL_BasisDSL_lmI (CL_Str "a") CL_BasisDSL_prop
            (CL_BasisDSL_lmI (CL_Str "b") CL_BasisDSL_prop
               (CL_BasisDSL_lmI (CL_Str "motive") CL_andRecMotive
                  (CL_BasisDSL_lm (CL_Str "intro") CL_andRecMinor
                     (CL_BasisDSL_lm (CL_Str "left") (CL_BasisDSL_bv 3)
                        (CL_BasisDSL_lm (CL_Str "right") (CL_BasisDSL_bv 3)
                           (CL_BasisDSL_ap2 (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0))))))))]
End

(* Lean: ConLeche.andPin  ConLeche/Kernel/Basis/And.lean:94-95 *)
Definition CL_andPin_def:
  CL_andPin = [CL_andRaw; CL_andIntroRaw; CL_andRecRaw]
End

(* Lean: ConLeche.andPinNames  ConLeche/Kernel/Basis/And.lean:97-99 *)
Definition CL_andPinNames_def:
  CL_andPinNames = [CL_andName; CL_andIntroName; CL_andRecName]
End
