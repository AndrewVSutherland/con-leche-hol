Theory CLT_Verify_Denote_Pinned
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Verify_Level
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.PinCopy  ConLeche/Verify/Denote/Pinned.lean:61-66 *)
Definition CL_Verify_PinCopy_def:
  CL_Verify_PinCopy ci pin <=>
    ci = CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal ci).levelParams /\
    ALL_DISTINCT (CL_ConstantInfo_toConstantVal ci).levelParams /\
    LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams =
      LENGTH (CL_ConstantInfo_toConstantVal pin).levelParams
End

(* Lean: ConLeche.Verify.pinnedStructT  ConLeche/Verify/Denote/Pinned.lean:25-59 *)
Definition CL_Verify_pinnedStructT_def:
  CL_Verify_pinnedStructT n psi =
    if n = CL_natName then
      SOME (CL_Term_Term_const CL_Term_BConst_nat [])
    else if n = CL_natZeroName then
      SOME (CL_Term_Term_const CL_Term_BConst_natZero [])
    else if n = CL_natSuccName then
      SOME (CL_Term_Term_const CL_Term_BConst_natSucc [])
    else if n = CL_Name_str CL_natName (CL_Str "rec") then
      SOME (CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])
    else if n = CL_emptyName then
      SOME (CL_Term_Term_const CL_Term_BConst_empty [1])
    else if n = CL_Name_str CL_emptyName (CL_Str "rec") then
      SOME (CL_Term_Term_const CL_Term_BConst_emptyRec [1; psi CL_uN])
    else if n = CL_falseName then
      SOME (CL_Term_Term_const CL_Term_BConst_empty [0])
    else if n = CL_Name_str CL_falseName (CL_Str "rec") then
      SOME (CL_Term_Term_const CL_Term_BConst_emptyRec [0; psi CL_uN])
    else if n = CL_quotName then
      SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])
    else if n = CL_quotMkName then
      SOME (CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN])
    else if n = CL_quotLiftName then
      SOME (CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN])
    else if n = CL_quotIndName then
      SOME (CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN])
    else if n = CL_quotSoundName then
      SOME CL_Term_Term_prf
    else
      NONE
End

(* Lean: ConLeche.Verify.PinLinked  ConLeche/Verify/Denote/Pinned.lean:73-83 *)
Definition CL_Verify_PinLinked_def:
  CL_Verify_PinLinked env n ci <=>
    !(cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list).
      ci = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
      (!(rl:CL_RecRule).
         MEM rl rules ==>
         rl.fire = CL_RecRuleFire_plain ==>
         (!(cvj:CL_ConstantVal) cnP cnF TT.
            CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
            (!us.
               LENGTH us = LENGTH cv.levelParams ==>
               MAP (\p. CL_Level_subst cv.levelParams us (CL_Level_param p)) cvj.levelParams =
                 MAP
                   (\p.
                      CL_Level_subst (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams us
                        (CL_Level_param p))
                   (CL_ConstantInfo_toConstantVal (CL_pinnedInfo rl.ctor)).levelParams)))
End

(* Lean: ConLeche.Verify.pinVal  ConLeche/Verify/Denote/Pinned.lean:68-71 *)
Definition CL_Verify_pinVal_def:
  CL_Verify_pinVal pin ps psi = CL_Level_substFn psi pin (MAP CL_Level_param ps)
End

(* Lean: ConLeche.Verify.BasisPinnedTT  ConLeche/Verify/Denote/Pinned.lean:94-113 *)
Definition CL_Verify_BasisPinnedTT_def:
  CL_Verify_BasisPinnedTT env cval <=>
    !n ci.
      CL_Env_findQ env n = SOME ci ==>
      MEM n CL_reservedBasisNames ==>
      CL_Verify_PinCopy ci (CL_pinnedInfo n) /\
      CL_Verify_PinLinked env n ci /\
      (!t psi.
         CL_Verify_pinnedStructT n
           (CL_Verify_pinVal (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams
              (CL_ConstantInfo_toConstantVal ci).levelParams
              psi) =
           SOME t ==>
         cval n psi = t)
End
