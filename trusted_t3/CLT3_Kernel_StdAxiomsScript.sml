Theory CLT3_Kernel_StdAxioms
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ConstantVal.matchesPin  ConLeche/Kernel/StdAxioms.lean:57-91 *)
Definition CL_ConstantVal_matchesPin_def:
  CL_ConstantVal_matchesPin (cv:CL_ConstantVal) (pin:CL_ConstantVal) <=>
    (cv.name = pin.name /\ cv.levelParams = pin.levelParams) /\ cv.type = pin.type
End

(* Lean: ConLeche.choiceName  ConLeche/Kernel/StdAxioms.lean:36-37 *)
Definition CL_choiceName_def:
  CL_choiceName = CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Classical")) (CL_Str "choice")
End

(* Lean: ConLeche.propextName  ConLeche/Kernel/StdAxioms.lean:33-34 *)
Definition CL_propextName_def:
  CL_propextName = CL_Name_str CL_Name_anonymous (CL_Str "propext")
End

(* Lean: ConLeche.nonemptyName  ConLeche/Kernel/StdAxioms.lean:48-49 *)
Definition CL_nonemptyName_def:
  CL_nonemptyName = CL_Name_str CL_Name_anonymous (CL_Str "Nonempty")
End

(* Lean: ConLeche.choiceA  ConLeche/Kernel/StdAxioms.lean:161-166 *)
Definition CL_choiceA_def:
  CL_choiceA =
    (<| name := CL_choiceName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_pi [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u) (CL_BasisDSL_piA (CL_Expr_app (CL_BasisDSL_cnst CL_nonemptyName [CL_BasisDSL_u]) (CL_BasisDSL_bv 0)) (CL_BasisDSL_bv 1)) |> : CL_ConstantVal)
End

(* Lean: ConLeche.iffName  ConLeche/Kernel/StdAxioms.lean:39-40 *)
Definition CL_iffName_def:
  CL_iffName = CL_Name_str CL_Name_anonymous (CL_Str "Iff")
End

(* Lean: ConLeche.iffA  ConLeche/Kernel/StdAxioms.lean:93-95 *)
Definition CL_iffA_def:
  CL_iffA =
    CL_ConstantInfo_indInfo
      (<| name := CL_iffName ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "b") CL_BasisDSL_prop CL_BasisDSL_prop) |> : CL_ConstantVal)
      (<| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |> : CL_IndCaps)
End

(* Lean: ConLeche.iffIntroName  ConLeche/Kernel/StdAxioms.lean:42-43 *)
Definition CL_iffIntroName_def:
  CL_iffIntroName = CL_Name_str CL_iffName (CL_Str "intro")
End

(* Lean: ConLeche.iffIntroA  ConLeche/Kernel/StdAxioms.lean:97-105 *)
Definition CL_iffIntroA_def:
  CL_iffIntroA =
    CL_ConstantInfo_ctorInfo
      (<| name := CL_iffIntroName ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "b") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "mp") (CL_BasisDSL_piA (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 1)) (CL_BasisDSL_pi (CL_Str "mpr") (CL_BasisDSL_piA (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 3)) (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_iffName []) (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 2))))) |> : CL_ConstantVal)
      2
      2
      CL_iffName
End

(* Lean: ConLeche.iffRecIntro  ConLeche/Kernel/StdAxioms.lean:107-112 *)
Definition CL_iffRecIntro_def:
  CL_iffRecIntro =
    CL_BasisDSL_pi (CL_Str "mp") (CL_BasisDSL_pi (CL_Str "right") (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 2))
      (CL_BasisDSL_pi (CL_Str "mpr") (CL_BasisDSL_piA (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 4))
         (CL_Expr_app (CL_BasisDSL_bv 2)
            (CL_BasisDSL_ap4 (CL_BasisDSL_cnst CL_iffIntroName []) (CL_BasisDSL_bv 4) (CL_BasisDSL_bv 3)
               (CL_BasisDSL_bv 1)
               (CL_BasisDSL_bv 0))))
End

(* Lean: ConLeche.iffRecName  ConLeche/Kernel/StdAxioms.lean:45-46 *)
Definition CL_iffRecName_def:
  CL_iffRecName = CL_Name_str CL_iffName (CL_Str "rec")
End

(* Lean: ConLeche.iffRecA  ConLeche/Kernel/StdAxioms.lean:114-124 *)
Definition CL_iffRecA_def:
  CL_iffRecA =
    CL_ConstantInfo_recInfo
      (<| name := CL_iffRecName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_pi (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "b") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "motive") (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_iffName []) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0)) (CL_BasisDSL_srt CL_BasisDSL_u)) (CL_BasisDSL_pi (CL_Str "intro") CL_iffRecIntro (CL_BasisDSL_pi (CL_Str "t") (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_iffName []) (CL_BasisDSL_bv 3) (CL_BasisDSL_bv 2)) (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0)))))) |> : CL_ConstantVal)
      4
      4
      F
      []
End

(* Lean: ConLeche.nonemptyA  ConLeche/Kernel/StdAxioms.lean:135-137 *)
Definition CL_nonemptyA_def:
  CL_nonemptyA =
    CL_ConstantInfo_indInfo
      (<| name := CL_nonemptyName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_pi [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u) CL_BasisDSL_prop |> : CL_ConstantVal)
      (<| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |> : CL_IndCaps)
End

(* Lean: ConLeche.nonemptyIntroName  ConLeche/Kernel/StdAxioms.lean:51-52 *)
Definition CL_nonemptyIntroName_def:
  CL_nonemptyIntroName = CL_Name_str CL_nonemptyName (CL_Str "intro")
End

(* Lean: ConLeche.nonemptyIntroA  ConLeche/Kernel/StdAxioms.lean:139-145 *)
Definition CL_nonemptyIntroA_def:
  CL_nonemptyIntroA =
    CL_ConstantInfo_ctorInfo
      (<| name := CL_nonemptyIntroName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_pi [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u) (CL_BasisDSL_pi (CL_Str "val") (CL_BasisDSL_bv 0) (CL_Expr_app (CL_BasisDSL_cnst CL_nonemptyName [CL_BasisDSL_u]) (CL_BasisDSL_bv 1))) |> : CL_ConstantVal)
      1
      1
      CL_nonemptyName
End

(* Lean: ConLeche.nonemptyRecName  ConLeche/Kernel/StdAxioms.lean:54-55 *)
Definition CL_nonemptyRecName_def:
  CL_nonemptyRecName = CL_Name_str CL_nonemptyName (CL_Str "rec")
End

(* Lean: ConLeche.nonemptyRecA  ConLeche/Kernel/StdAxioms.lean:147-159 *)
Definition CL_nonemptyRecA_def:
  CL_nonemptyRecA =
    CL_ConstantInfo_recInfo
      (<| name := CL_nonemptyRecName ; levelParams := [CL_BasisDSL_uN] ; type := CL_BasisDSL_pi [CL_Char_ofNat 945] (CL_BasisDSL_srt CL_BasisDSL_u) (CL_BasisDSL_pi (CL_Str "motive") (CL_BasisDSL_pi (CL_Str "t") (CL_Expr_app (CL_BasisDSL_cnst CL_nonemptyName [CL_BasisDSL_u]) (CL_BasisDSL_bv 0)) CL_BasisDSL_prop) (CL_BasisDSL_pi (CL_Str "intro") (CL_BasisDSL_pi (CL_Str "val") (CL_BasisDSL_bv 1) (CL_Expr_app (CL_BasisDSL_bv 1) (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_nonemptyIntroName [CL_BasisDSL_u]) (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0)))) (CL_BasisDSL_pi (CL_Str "t") (CL_Expr_app (CL_BasisDSL_cnst CL_nonemptyName [CL_BasisDSL_u]) (CL_BasisDSL_bv 2)) (CL_Expr_app (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 0))))) |> : CL_ConstantVal)
      3
      3
      F
      []
End

(* Lean: ConLeche.propextA  ConLeche/Kernel/StdAxioms.lean:126-133 *)
Definition CL_propextA_def:
  CL_propextA =
    (<| name := CL_propextName ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "a") CL_BasisDSL_prop (CL_BasisDSL_pi (CL_Str "b") CL_BasisDSL_prop (CL_BasisDSL_piA (CL_BasisDSL_ap2 (CL_BasisDSL_cnst CL_iffName []) (CL_BasisDSL_bv 1) (CL_BasisDSL_bv 0)) (CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_Level_succ CL_Level_zero]) CL_BasisDSL_prop (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1)))) |> : CL_ConstantVal)
End
