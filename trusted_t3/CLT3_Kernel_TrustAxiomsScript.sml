Theory CLT3_Kernel_TrustAxioms
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Name CLT3_Kernel_TrustPins CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.reduceBoolName  ConLeche/Kernel/TrustAxioms.lean:61-62 *)
Definition CL_reduceBoolName_def:
  CL_reduceBoolName = CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Lean")) (CL_Str "reduceBool")
End

(* Lean: ConLeche.reduceNatName  ConLeche/Kernel/TrustAxioms.lean:58-59 *)
Definition CL_reduceNatName_def:
  CL_reduceNatName = CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Lean")) (CL_Str "reduceNat")
End

(* Lean: ConLeche.reduceOpNames  ConLeche/Kernel/TrustAxioms.lean:70-71 *)
Definition CL_reduceOpNames_def:
  CL_reduceOpNames = [CL_reduceNatName; CL_reduceBoolName]
End

(* Lean: ConLeche.reduceDeclPin  ConLeche/Kernel/TrustAxioms.lean:188-193 *)
Definition CL_reduceDeclPin_def:
  CL_reduceDeclPin c = if c = CL_reduceNatName then CL_reduceNatDeclPin else CL_reduceBoolDeclPin
End

(* Lean: ConLeche.reduceElemTy  ConLeche/Kernel/TrustAxioms.lean:99-101 *)
Definition CL_reduceElemTy_def:
  CL_reduceElemTy c =
    if c = CL_reduceNatName then CL_Expr_const CL_natName [] else CL_Expr_const CL_boolName []
End

(* Lean: ConLeche.reduceCertVar  ConLeche/Kernel/TrustAxioms.lean:201-204 *)
Definition CL_reduceCertVar_def:
  CL_reduceCertVar c = CL_Expr_fvar 0 (CL_reduceElemTy c)
End

(* Lean: ConLeche.boolCvA  ConLeche/Kernel/TrustAxioms.lean:92-93 *)
Definition CL_boolCvA_def:
  CL_boolCvA =
    (<| name := CL_boolName ; levelParams := [] ; type := CL_Expr_sort (CL_Level_succ CL_Level_zero) |> : CL_ConstantVal)
End

(* Lean: ConLeche.reduceOpRaw  ConLeche/Kernel/TrustAxioms.lean:103-105 *)
Definition CL_reduceOpRaw_def:
  CL_reduceOpRaw c =
    (<| name := c ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "n") (CL_reduceElemTy c) (CL_reduceElemTy c) |> : CL_ConstantVal)
End

(* Lean: ConLeche.reduceBoolCvA  ConLeche/Kernel/TrustAxioms.lean:122-123 *)
Definition CL_reduceBoolCvA_def:
  CL_reduceBoolCvA = CL_reduceOpRaw CL_reduceBoolName
End

(* Lean: ConLeche.reduceNatCvA  ConLeche/Kernel/TrustAxioms.lean:119-120 *)
Definition CL_reduceNatCvA_def:
  CL_reduceNatCvA = CL_reduceOpRaw CL_reduceNatName
End

(* Lean: ConLeche.reduceOpCvA  ConLeche/Kernel/TrustAxioms.lean:131-133 *)
Definition CL_reduceOpCvA_def:
  CL_reduceOpCvA c = if c = CL_reduceNatName then CL_reduceNatCvA else CL_reduceBoolCvA
End

(* Lean: ConLeche.nativeAxiomTactic?  ConLeche/Kernel/TrustAxioms.lean:206-218 *)
Definition CL_nativeAxiomTacticQ_def:
  CL_nativeAxiomTacticQ (CL_Name_str (CL_Name_str (CL_Name_str _ str1) tac) ax) =
    (if str1 = CL_Str "_native" then
       if CL_Str "ax" <<= ax then
         SOME
           (if tac = CL_Str "decide" then
              CL_Str "decide +native"
            else
              CL_Name_render (CL_Name_str CL_Name_anonymous tac))
       else
         NONE
     else
       NONE) /\
  CL_nativeAxiomTacticQ _ = NONE
End

(* Lean: ConLeche.nonStdAxiomMsg  ConLeche/Kernel/TrustAxioms.lean:220-228 *)
Definition CL_nonStdAxiomMsg_def:
  CL_nonStdAxiomMsg n =
    case CL_nativeAxiomTacticQ n of
      SOME tac =>
          I (CL_Str "non-standard axiom (") ++ CL_Name_render n ++
            I
              [CL_Char_ofNat 41;
               CL_Char_ofNat 44;
               CL_Char_ofNat 32;
               CL_Char_ofNat 97;
               CL_Char_ofNat 112;
               CL_Char_ofNat 112;
               CL_Char_ofNat 97;
               CL_Char_ofNat 114;
               CL_Char_ofNat 101;
               CL_Char_ofNat 110;
               CL_Char_ofNat 116;
               CL_Char_ofNat 108;
               CL_Char_ofNat 121;
               CL_Char_ofNat 32;
               CL_Char_ofNat 97;
               CL_Char_ofNat 100;
               CL_Char_ofNat 100;
               CL_Char_ofNat 101;
               CL_Char_ofNat 100;
               CL_Char_ofNat 32;
               CL_Char_ofNat 98;
               CL_Char_ofNat 121;
               CL_Char_ofNat 32;
               CL_Char_ofNat 116;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 32;
               CL_Char_ofNat 96] ++
            I tac ++
            I
              [CL_Char_ofNat 96;
               CL_Char_ofNat 32;
               CL_Char_ofNat 116;
               CL_Char_ofNat 97;
               CL_Char_ofNat 99;
               CL_Char_ofNat 116;
               CL_Char_ofNat 105;
               CL_Char_ofNat 99;
               CL_Char_ofNat 59;
               CL_Char_ofNat 32;
               CL_Char_ofNat 99;
               CL_Char_ofNat 111;
               CL_Char_ofNat 110;
               CL_Char_ofNat 45;
               CL_Char_ofNat 108;
               CL_Char_ofNat 101;
               CL_Char_ofNat 99;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 32;
               CL_Char_ofNat 100;
               CL_Char_ofNat 111;
               CL_Char_ofNat 101;
               CL_Char_ofNat 115;
               CL_Char_ofNat 32;
               CL_Char_ofNat 110;
               CL_Char_ofNat 111;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 115;
               CL_Char_ofNat 117;
               CL_Char_ofNat 112;
               CL_Char_ofNat 112;
               CL_Char_ofNat 111;
               CL_Char_ofNat 114;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 115;
               CL_Char_ofNat 117;
               CL_Char_ofNat 99;
               CL_Char_ofNat 104;
               CL_Char_ofNat 32;
               CL_Char_ofNat 97;
               CL_Char_ofNat 120;
               CL_Char_ofNat 105;
               CL_Char_ofNat 111;
               CL_Char_ofNat 109;
               CL_Char_ofNat 115;
               CL_Char_ofNat 32;
               CL_Char_ofNat 97;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 116;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 32;
               CL_Char_ofNat 109;
               CL_Char_ofNat 111;
               CL_Char_ofNat 109;
               CL_Char_ofNat 101;
               CL_Char_ofNat 110;
               CL_Char_ofNat 116]
    | NONE =>
          I (CL_Str "non-standard axiom (") ++ CL_Name_render n ++
            I (CL_Str "); con-leche does not support such axioms at the moment")
End

(* Lean: ConLeche.ofReduceNatName  ConLeche/Kernel/TrustAxioms.lean:64-65 *)
Definition CL_ofReduceNatName_def:
  CL_ofReduceNatName = CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Lean")) (CL_Str "ofReduceNat")
End

(* Lean: ConLeche.ofReduceOp  ConLeche/Kernel/TrustAxioms.lean:73-75 *)
Definition CL_ofReduceOp_def:
  CL_ofReduceOp n = if n = CL_ofReduceNatName then CL_reduceNatName else CL_reduceBoolName
End

(* Lean: ConLeche.ofReduceBoolName  ConLeche/Kernel/TrustAxioms.lean:67-68 *)
Definition CL_ofReduceBoolName_def:
  CL_ofReduceBoolName = CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Lean")) (CL_Str "ofReduceBool")
End

(* Lean: ConLeche.ofReduceRaw  ConLeche/Kernel/TrustAxioms.lean:107-117 *)
Definition CL_ofReduceRaw_def:
  CL_ofReduceRaw n =
    let c = CL_ofReduceOp n in
    let tau = CL_reduceElemTy c in
    let eqApp = (\x y. CL_BasisDSL_ap3 (CL_BasisDSL_cnst CL_eqName [CL_Level_succ CL_Level_zero]) tau x y) in
    (<| name := n ; levelParams := [] ; type := CL_BasisDSL_pi (CL_Str "a") tau (CL_BasisDSL_pi (CL_Str "b") tau (CL_BasisDSL_pi (CL_Str "h") (eqApp (CL_Expr_app (CL_BasisDSL_cnst c []) (CL_BasisDSL_bv 1)) (CL_BasisDSL_bv 0)) (eqApp (CL_BasisDSL_bv 2) (CL_BasisDSL_bv 1)))) |> : CL_ConstantVal)
End

(* Lean: ConLeche.ofReduceBoolA  ConLeche/Kernel/TrustAxioms.lean:128-129 *)
Definition CL_ofReduceBoolA_def:
  CL_ofReduceBoolA = CL_ofReduceRaw CL_ofReduceBoolName
End

(* Lean: ConLeche.ofReduceNatA  ConLeche/Kernel/TrustAxioms.lean:125-126 *)
Definition CL_ofReduceNatA_def:
  CL_ofReduceNatA = CL_ofReduceRaw CL_ofReduceNatName
End

(* Lean: ConLeche.ofReducePinA  ConLeche/Kernel/TrustAxioms.lean:135-137 *)
Definition CL_ofReducePinA_def:
  CL_ofReducePinA n = if n = CL_ofReduceNatName then CL_ofReduceNatA else CL_ofReduceBoolA
End

(* Lean: ConLeche.trustCompilerName  ConLeche/Kernel/TrustAxioms.lean:55-56 *)
Definition CL_trustCompilerName_def:
  CL_trustCompilerName =
    CL_Name_str (CL_Name_str CL_Name_anonymous (CL_Str "Lean")) (CL_Str "trustCompiler")
End

(* Lean: ConLeche.trueName  ConLeche/Kernel/TrustAxioms.lean:49-50 *)
Definition CL_trueName_def:
  CL_trueName = CL_Name_str CL_Name_anonymous (CL_Str "True")
End

(* Lean: ConLeche.trueCvA  ConLeche/Kernel/TrustAxioms.lean:83-84 *)
Definition CL_trueCvA_def:
  CL_trueCvA =
    (<| name := CL_trueName ; levelParams := [] ; type := CL_Expr_sort CL_Level_zero |> : CL_ConstantVal)
End

(* Lean: ConLeche.trueIntroName  ConLeche/Kernel/TrustAxioms.lean:52-53 *)
Definition CL_trueIntroName_def:
  CL_trueIntroName = CL_Name_str CL_trueName (CL_Str "intro")
End

(* Lean: ConLeche.trueIntroCvA  ConLeche/Kernel/TrustAxioms.lean:86-87 *)
Definition CL_trueIntroCvA_def:
  CL_trueIntroCvA =
    (<| name := CL_trueIntroName ; levelParams := [] ; type := CL_Expr_const CL_trueName [] |> : CL_ConstantVal)
End

(* Lean: ConLeche.trustCompilerA  ConLeche/Kernel/TrustAxioms.lean:89-90 *)
Definition CL_trustCompilerA_def:
  CL_trustCompilerA =
    (<| name := CL_trustCompilerName ; levelParams := [] ; type := CL_Expr_const CL_trueName [] |> : CL_ConstantVal)
End

(* Lean: ConLeche.reduceElemName  ConLeche/Kernel/TrustAxioms.lean:95-97 *)
Definition CL_reduceElemName_def:
  CL_reduceElemName c = if c = CL_reduceNatName then CL_natName else CL_boolName
End
