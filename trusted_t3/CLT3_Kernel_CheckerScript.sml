Theory CLT3_Kernel_Checker
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_CheckerBase CLT3_Kernel_NatOpPinSet CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.divModCertApplied  ConLeche/Kernel/Checker.lean:242-255 *)
Definition CL_divModCertApplied_def:
  CL_divModCertApplied proofS hyps =
    let base = CL_Expr_app (CL_Expr_app proofS (CL_Expr_fvar 0 (CL_Expr_const CL_natName [])))
            (CL_Expr_fvar 1 (CL_Expr_const CL_natName [])) in
    case hyps of
      [h1] => CL_Expr_app base (CL_Expr_fvar 2 h1)
    | [h1; h2] => CL_Expr_app (CL_Expr_app base (CL_Expr_fvar 2 h1)) (CL_Expr_fvar 3 h2)
    | _ => base
End

(* Lean: ConLeche.divModCertStmts  ConLeche/Kernel/Checker.lean:162-240 *)
Definition CL_divModCertStmts_def:
  CL_divModCertStmts c =
    let natTy = CL_Expr_const CL_natName [] in
    let x = CL_Expr_fvar 0 natTy in
    let y = CL_Expr_fvar 1 natTy in
    let onee = CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_const CL_natZeroName []) in
    let ble2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) a) b) in
    let eqB = (\a b.
             CL_Expr_app
               (CL_Expr_app
                  (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                     (CL_Expr_const CL_boolName []))
                  a)
               b) in
    let eqN = (\a b.
             CL_Expr_app
               (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) natTy) a)
               b) in
    let op2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) in
    let sub2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natSubName []) a) b) in
    let bT = CL_Expr_const CL_boolTrueName [] in
    let bF = CL_Expr_const CL_boolFalseName [] in
    let z = CL_Expr_const CL_natZeroName [] in
    let two = CL_Expr_app (CL_Expr_const CL_natSuccName []) onee in
    let mod2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natModName []) a) b) in
    let div2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natDivName []) a) b) in
    let add2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natAddName []) a) b) in
    let mul2 = (\a b. CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natMulName []) a) b) in
    if c = CL_natGcdName then
      [([eqB (ble2 onee x) bT], eqN (op2 x y) (op2 (mod2 y x) x));
       ([eqB (ble2 onee x) bF], eqN (op2 x y) y)]
    else if c = CL_natShiftLeftName then
      [([eqB (ble2 onee y) bT], eqN (op2 x y) (op2 (mul2 two x) (sub2 y onee)));
       ([eqB (ble2 onee y) bF], eqN (op2 x y) x)]
    else if c = CL_natShiftRightName then
      [([eqB (ble2 onee y) bT], eqN (op2 x y) (div2 (op2 x (sub2 y onee)) two));
       ([eqB (ble2 onee y) bF], eqN (op2 x y) x)]
    else if c = CL_natLandName then
      [([eqB (ble2 onee x) bT],
        eqN (op2 x y) (add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mul2 (mod2 x two) (mod2 y two))));
       ([eqB (ble2 onee x) bF], eqN (op2 x y) z)]
    else if c = CL_natLorName then
      [([eqB (ble2 onee x) bT],
        eqN (op2 x y)
          (add2 (mul2 two (op2 (div2 x two) (div2 y two)))
             (sub2 (add2 (mod2 x two) (mod2 y two)) (mul2 (mod2 x two) (mod2 y two)))));
       ([eqB (ble2 onee x) bF], eqN (op2 x y) y)]
    else if c = CL_natXorName then
      [([eqB (ble2 onee x) bT],
        eqN (op2 x y)
          (add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mod2 (add2 (mod2 x two) (mod2 y two)) two)));
       ([eqB (ble2 onee x) bF], eqN (op2 x y) y)]
    else
      let recRhs = (if c = CL_natDivName then
               CL_Expr_app (CL_Expr_const CL_natSuccName []) (op2 (sub2 x y) y)
             else
               op2 (sub2 x y) y) in
      let baseRhs = (if c = CL_natDivName then CL_Expr_const CL_natZeroName [] else x) in
      [([eqB (ble2 y x) bT; eqB (ble2 onee y) bT], eqN (op2 x y) recRhs);
       ([eqB (ble2 y x) bF], eqN (op2 x y) baseRhs);
       ([eqB (ble2 onee y) bF], eqN (op2 x y) baseRhs)]
End

(* Lean: ConLeche.divModDeclPin  ConLeche/Kernel/Checker.lean:113-125 *)
Definition CL_divModDeclPin_def:
  CL_divModDeclPin ps c =
    if c = CL_natDivName then
      ps.divPin
    else if c = CL_natGcdName then
      ps.gcdPin
    else if c = CL_natLandName then
      ps.landPin
    else if c = CL_natLorName then
      ps.lorPin
    else if c = CL_natXorName then
      ps.xorPin
    else if c = CL_natShiftLeftName then
      ps.shiftLeftPin
    else if c = CL_natShiftRightName then
      ps.shiftRightPin
    else
      ps.modPin
End

(* Lean: ConLeche.divModTypePins  ConLeche/Kernel/Checker.lean:139-151 *)
Definition CL_divModTypePins_def:
  CL_divModTypePins ps c =
    if c = CL_natDivName then
      ps.divTypePins
    else if c = CL_natGcdName then
      ps.gcdTypePins
    else if c = CL_natLandName then
      ps.landTypePins
    else if c = CL_natLorName then
      ps.lorTypePins
    else if c = CL_natXorName then
      ps.xorTypePins
    else if c = CL_natShiftLeftName then
      ps.shiftLeftTypePins
    else if c = CL_natShiftRightName then
      ps.shiftRightTypePins
    else
      ps.modTypePins
End

(* Lean: ConLeche.divModAttemptReason  ConLeche/Kernel/Checker.lean:370-374 *)
Definition CL_divModAttemptReason_def:
  CL_divModAttemptReason ps =
    I ps.toolchain ++ I (CL_Str ": a type pin or the pin not definitionally equal, or a certificate failed")
End

(* Lean: ConLeche.divModCertProofs  ConLeche/Kernel/Checker.lean:127-137 *)
Definition CL_divModCertProofs_def:
  CL_divModCertProofs ps c =
    if c = CL_natDivName then
      ps.divProofs
    else if c = CL_natGcdName then
      ps.gcdProofs
    else if c = CL_natLandName then
      ps.landProofs
    else if c = CL_natLorName then
      ps.lorProofs
    else if c = CL_natXorName then
      ps.xorProofs
    else if c = CL_natShiftLeftName then
      ps.shiftLeftProofs
    else if c = CL_natShiftRightName then
      ps.shiftRightProofs
    else
      ps.modProofs
End

(* Lean: ConLeche.certifyNatEqs  ConLeche/Kernel/Checker.lean:103-111 *)
Definition CL_certifyNatEqs_def:
  CL_certifyNatEqs ops env [] = CL_StateT_pure T /\
  CL_certifyNatEqs ops env (eq :: rest) =
    CL_StateT_bind (ops.isDefEq env 2 (FST eq) (SND eq)) (\r.
    if r then CL_certifyNatEqs ops env rest else CL_StateT_pure F)
End
