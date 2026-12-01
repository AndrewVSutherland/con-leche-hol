Theory CLT_Kernel_Basis
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecRuleFire.atLps  ConLeche/Kernel/Basis.lean:58-61 *)
Definition CL_RecRuleFire_atLps_def:
  CL_RecRuleFire_atLps lps us (CL_RecRuleFire_levels lvls) =
    CL_RecRuleFire_levels (MAP (CL_Level_subst lps us) lvls) /\
  CL_RecRuleFire_atLps lps us f = f
End

(* Lean: ConLeche.ConstantVal.atLps  ConLeche/Kernel/Basis.lean:54-56 *)
Definition CL_ConstantVal_atLps_def:
  CL_ConstantVal_atLps (cv:CL_ConstantVal) ps =
    <| name := cv.name ;
       levelParams := ps ;
       type := CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param ps) cv.type |>
End

(* Lean: ConLeche.ConstantInfo.atLps  ConLeche/Kernel/Basis.lean:63-79 *)
Definition CL_ConstantInfo_atLps_def:
  CL_ConstantInfo_atLps ci ps =
    let lps = (CL_ConstantInfo_toConstantVal ci).levelParams in
    let us = MAP CL_Level_param ps in
    case ci of
      CL_ConstantInfo_axiomInfo cv => CL_ConstantInfo_axiomInfo (CL_ConstantVal_atLps cv ps)
    | CL_ConstantInfo_defnInfo cv v h =>
          CL_ConstantInfo_defnInfo (CL_ConstantVal_atLps cv ps) (CL_Expr_instantiateLevelParams lps us v) h
    | CL_ConstantInfo_thmInfo cv => CL_ConstantInfo_thmInfo (CL_ConstantVal_atLps cv ps)
    | CL_ConstantInfo_indInfo cv caps => CL_ConstantInfo_indInfo (CL_ConstantVal_atLps cv ps) caps
    | CL_ConstantInfo_ctorInfo cv nP nF TT => CL_ConstantInfo_ctorInfo (CL_ConstantVal_atLps cv ps) nP nF TT
    | CL_ConstantInfo_recInfo cv mI rP isK rules =>
          CL_ConstantInfo_recInfo (CL_ConstantVal_atLps cv ps) mI rP isK
            (MAP
               (\(rl:CL_RecRule).
                  <| ctor := rl.ctor ;
                     nfields := rl.nfields ;
                     fire := CL_RecRuleFire_atLps lps us rl.fire ;
                     rhs := CL_Expr_instantiateLevelParams lps us rl.rhs |>)
               rules)
End
