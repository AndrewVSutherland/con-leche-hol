Theory CLT3_Kernel_CoreDefs
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_PropRead
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.teleArityOk  ConLeche/Kernel/CoreDefs.lean:836-844 *)
Definition CL_teleArityOk_def:
  (CL_teleArityOk : CL_Expr -> CL_Expr list -> bool) ty args <=> IS_SOME (CL_Expr_peelPis (LENGTH args) ty)
End

(* Lean: ConLeche.eagerReduceName  ConLeche/Kernel/CoreDefs.lean:444-446 *)
Definition CL_eagerReduceName_def:
  CL_eagerReduceName = CL_Name_str CL_Name_anonymous (CL_Str "eagerReduce")
End

(* Lean: ConLeche.Expr.isEagerReduce  ConLeche/Kernel/CoreDefs.lean:448-453 *)
Definition CL_Expr_isEagerReduce_def:
  (CL_Expr_isEagerReduce (CL_Expr_app (CL_Expr_app (CL_Expr_const c _) _) _) <=> c = CL_eagerReduceName) /\
  (CL_Expr_isEagerReduce _ <=> F)
End

(* Lean: ConLeche.natOpNames  ConLeche/Kernel/CoreDefs.lean:458-466 *)
Definition CL_natOpNames_def:
  CL_natOpNames =
    [CL_natPredName;
     CL_natAddName;
     CL_natSubName;
     CL_natMulName;
     CL_natPowName;
     CL_natBeqName;
     CL_natBleName]
End

(* Lean: ConLeche.natOpName  ConLeche/Kernel/CoreDefs.lean:483-487 *)
Definition CL_natOpName_def:
  CL_natOpName n <=> MEM n CL_natOpNames \/ MEM n CL_natDivModNames
End

(* Lean: ConLeche.Expr.substConst0  ConLeche/Kernel/CoreDefs.lean:640-646 *)
Definition CL_Expr_substConst0_def:
  CL_Expr_substConst0 n r (CL_Expr_const c us) = (if c = n /\ us = [] then r else CL_Expr_const c us) /\
  CL_Expr_substConst0 n r (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_substConst0 n r f) (CL_Expr_substConst0 n r a) /\
  CL_Expr_substConst0 n r e = e
End

(* Lean: ConLeche.Expr.substConstAll  ConLeche/Kernel/CoreDefs.lean:648-664 *)
Definition CL_Expr_substConstAll_def:
  CL_Expr_substConstAll n r (CL_Expr_const c us) = (if c = n /\ us = [] then r else CL_Expr_const c us) /\
  CL_Expr_substConstAll n r (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_substConstAll n r f) (CL_Expr_substConstAll n r a) /\
  CL_Expr_substConstAll n r (CL_Expr_lam ty b) =
    CL_Expr_lam (CL_Expr_substConstAll n r ty) (CL_Expr_substConstAll n r b) /\
  CL_Expr_substConstAll n r (CL_Expr_forallE ty b) =
    CL_Expr_forallE (CL_Expr_substConstAll n r ty) (CL_Expr_substConstAll n r b) /\
  CL_Expr_substConstAll n r (CL_Expr_letE ty v b) =
    CL_Expr_letE (CL_Expr_substConstAll n r ty) (CL_Expr_substConstAll n r v) (CL_Expr_substConstAll n r b) /\
  CL_Expr_substConstAll n r (CL_Expr_proj s i e) = CL_Expr_proj s i (CL_Expr_substConstAll n r e) /\
  CL_Expr_substConstAll n r e = e
End

(* Lean: ConLeche.natOpDeps  ConLeche/Kernel/CoreDefs.lean:528-551 *)
Definition CL_natOpDeps_def:
  CL_natOpDeps c =
    if c = CL_natPredName then
      [CL_natPredName]
    else if c = CL_natAddName then
      [CL_natAddName]
    else if c = CL_natSubName then
      [CL_natPredName; CL_natSubName]
    else if c = CL_natMulName then
      [CL_natAddName; CL_natMulName]
    else if c = CL_natPowName then
      [CL_natAddName; CL_natMulName; CL_natPowName]
    else if c = CL_natBeqName then
      [CL_natBeqName]
    else if c = CL_natBleName then
      [CL_natBleName]
    else if c = CL_natDivName then
      [CL_natPredName; CL_natSubName; CL_natBleName; CL_natDivName]
    else if c = CL_natModName then
      [CL_natPredName; CL_natSubName; CL_natBleName; CL_natModName]
    else if c = CL_natGcdName then
      [CL_natBleName; CL_natModName; CL_natGcdName]
    else if c = CL_natLandName then
      [CL_natAddName; CL_natMulName; CL_natBleName; CL_natDivName; CL_natModName; CL_natLandName]
    else if c = CL_natLorName then
      [CL_natAddName;
       CL_natSubName;
       CL_natMulName;
       CL_natBleName;
       CL_natDivName;
       CL_natModName;
       CL_natLorName]
    else if c = CL_natXorName then
      [CL_natAddName; CL_natMulName; CL_natBleName; CL_natDivName; CL_natModName; CL_natXorName]
    else if c = CL_natShiftLeftName then
      [CL_natSubName; CL_natMulName; CL_natBleName; CL_natShiftLeftName]
    else if c = CL_natShiftRightName then
      [CL_natSubName; CL_natBleName; CL_natDivName; CL_natShiftRightName]
    else
      []
End

(* Lean: ConLeche.formerDefHeaded  ConLeche/Kernel/CoreDefs.lean:75-77 *)
Definition CL_formerDefHeaded_def:
  CL_formerDefHeaded (cv:CL_ConstantVal) <=> IS_NONE (CL_formerResSort cv.type)
End

(* Lean: ConLeche.litGuardNames  ConLeche/Kernel/CoreDefs.lean:505-510 *)
Definition CL_litGuardNames_def:
  CL_litGuardNames =
    [CL_natName;
     CL_natZeroName;
     CL_natSuccName;
     CL_stringName;
     CL_stringOfListName;
     CL_listName;
     CL_listNilName;
     CL_listConsName;
     CL_charName;
     CL_charOfNatName]
End

(* Lean: ConLeche.reservedRecName  ConLeche/Kernel/CoreDefs.lean:512-526 *)
Definition CL_reservedRecName_def:
  CL_reservedRecName n <=>
    ((((MEM n CL_litGuardNames \/ MEM n CL_natOpNames) \/ MEM n CL_natDivModNames) \/ n = CL_boolName) \/
     n = CL_boolTrueName) \/
    n = CL_boolFalseName
End

(* Lean: ConLeche.natOpEquations  ConLeche/Kernel/CoreDefs.lean:553-582 *)
Definition CL_natOpEquations_def:
  CL_natOpEquations d c =
    let natTy = CL_Expr_const CL_natName [] in
    let x = CL_Expr_fvar d natTy in
    let y = CL_Expr_fvar (d + 1) natTy in
    let z = CL_Expr_const CL_natZeroName [] in
    let s = (\x1. CL_Expr_app (CL_Expr_const CL_natSuccName []) x1) in
    let ap1 = (\n a. CL_Expr_app (CL_Expr_const n []) a) in
    let ap2 = (\n a b. CL_Expr_app (CL_Expr_app (CL_Expr_const n []) a) b) in
    let bT = CL_Expr_const CL_boolTrueName [] in
    let bF = CL_Expr_const CL_boolFalseName [] in
    if c = CL_natPredName then
      [(ap1 c z, z); (ap1 c (s x), x)]
    else if c = CL_natAddName then
      [(ap2 c x z, x); (ap2 c x (s y), s (ap2 c x y))]
    else if c = CL_natSubName then
      [(ap2 c x z, x); (ap2 c x (s y), ap1 CL_natPredName (ap2 c x y))]
    else if c = CL_natMulName then
      [(ap2 c x z, z); (ap2 c x (s y), ap2 CL_natAddName (ap2 c x y) x)]
    else if c = CL_natPowName then
      [(ap2 c x z, s z); (ap2 c x (s y), ap2 CL_natMulName (ap2 c x y) x)]
    else if c = CL_natBeqName then
      [(ap2 c z z, bT); (ap2 c z (s y), bF); (ap2 c (s x) z, bF); (ap2 c (s x) (s y), ap2 c x y)]
    else if c = CL_natBleName then
      [(ap2 c z y, bT); (ap2 c (s x) z, bF); (ap2 c (s x) (s y), ap2 c x y)]
    else
      []
End
