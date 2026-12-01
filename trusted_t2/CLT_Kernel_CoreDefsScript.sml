Theory CLT_Kernel_CoreDefs
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_And CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_PropRead CLT_Kernel_PropWhen
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natPredName  ConLeche/Kernel/CoreDefs.lean:427-427 *)
Definition CL_natPredName_def:
  CL_natPredName = CL_Name_str CL_natName (CL_Str "pred")
End

(* Lean: ConLeche.natAddName  ConLeche/Kernel/CoreDefs.lean:428-428 *)
Definition CL_natAddName_def:
  CL_natAddName = CL_Name_str CL_natName (CL_Str "add")
End

(* Lean: ConLeche.natSubName  ConLeche/Kernel/CoreDefs.lean:429-429 *)
Definition CL_natSubName_def:
  CL_natSubName = CL_Name_str CL_natName (CL_Str "sub")
End

(* Lean: ConLeche.natMulName  ConLeche/Kernel/CoreDefs.lean:430-430 *)
Definition CL_natMulName_def:
  CL_natMulName = CL_Name_str CL_natName (CL_Str "mul")
End

(* Lean: ConLeche.natPowName  ConLeche/Kernel/CoreDefs.lean:431-431 *)
Definition CL_natPowName_def:
  CL_natPowName = CL_Name_str CL_natName (CL_Str "pow")
End

(* Lean: ConLeche.natBeqName  ConLeche/Kernel/CoreDefs.lean:432-432 *)
Definition CL_natBeqName_def:
  CL_natBeqName = CL_Name_str CL_natName (CL_Str "beq")
End

(* Lean: ConLeche.natBleName  ConLeche/Kernel/CoreDefs.lean:433-433 *)
Definition CL_natBleName_def:
  CL_natBleName = CL_Name_str CL_natName (CL_Str "ble")
End

(* Lean: ConLeche.natDivName  ConLeche/Kernel/CoreDefs.lean:434-434 *)
Definition CL_natDivName_def:
  CL_natDivName = CL_Name_str CL_natName (CL_Str "div")
End

(* Lean: ConLeche.natModName  ConLeche/Kernel/CoreDefs.lean:435-435 *)
Definition CL_natModName_def:
  CL_natModName = CL_Name_str CL_natName (CL_Str "mod")
End

(* Lean: ConLeche.natGcdName  ConLeche/Kernel/CoreDefs.lean:436-436 *)
Definition CL_natGcdName_def:
  CL_natGcdName = CL_Name_str CL_natName (CL_Str "gcd")
End

(* Lean: ConLeche.natLandName  ConLeche/Kernel/CoreDefs.lean:437-437 *)
Definition CL_natLandName_def:
  CL_natLandName = CL_Name_str CL_natName (CL_Str "land")
End

(* Lean: ConLeche.natLorName  ConLeche/Kernel/CoreDefs.lean:438-438 *)
Definition CL_natLorName_def:
  CL_natLorName = CL_Name_str CL_natName (CL_Str "lor")
End

(* Lean: ConLeche.natXorName  ConLeche/Kernel/CoreDefs.lean:439-439 *)
Definition CL_natXorName_def:
  CL_natXorName = CL_Name_str CL_natName (CL_Str "xor")
End

(* Lean: ConLeche.natShiftLeftName  ConLeche/Kernel/CoreDefs.lean:440-440 *)
Definition CL_natShiftLeftName_def:
  CL_natShiftLeftName = CL_Name_str CL_natName (CL_Str "shiftLeft")
End

(* Lean: ConLeche.natShiftRightName  ConLeche/Kernel/CoreDefs.lean:441-441 *)
Definition CL_natShiftRightName_def:
  CL_natShiftRightName = CL_Name_str CL_natName (CL_Str "shiftRight")
End

(* Lean: ConLeche.boolName  ConLeche/Kernel/CoreDefs.lean:442-442 *)
Definition CL_boolName_def:
  CL_boolName = CL_Name_str CL_Name_anonymous (CL_Str "Bool")
End

(* Lean: ConLeche.boolTrueName  ConLeche/Kernel/CoreDefs.lean:454-454 *)
Definition CL_boolTrueName_def:
  CL_boolTrueName = CL_Name_str CL_boolName (CL_Str "true")
End

(* Lean: ConLeche.boolFalseName  ConLeche/Kernel/CoreDefs.lean:455-455 *)
Definition CL_boolFalseName_def:
  CL_boolFalseName = CL_Name_str CL_boolName (CL_Str "false")
End

(* Lean: ConLeche.natDivModNames  ConLeche/Kernel/CoreDefs.lean:468-481 *)
Definition CL_natDivModNames_def:
  CL_natDivModNames =
    [CL_natDivName;
     CL_natModName;
     CL_natGcdName;
     CL_natLandName;
     CL_natLorName;
     CL_natXorName;
     CL_natShiftLeftName;
     CL_natShiftRightName]
End

(* Lean: ConLeche.natLitToConstructor  ConLeche/Kernel/CoreDefs.lean:164-170 *)
Definition CL_natLitToConstructor_def:
  CL_natLitToConstructor 0 = CL_Expr_const CL_natZeroName [] /\
  CL_natLitToConstructor (SUC k) =
    CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_lit (CL_Literal_natVal k))
End

(* Lean: ConLeche.strLitToConstructor  ConLeche/Kernel/CoreDefs.lean:260-271 *)
Definition CL_strLitToConstructor_def:
  CL_strLitToConstructor s =
    CL_Expr_app (CL_Expr_const CL_stringOfListName [])
      (FOLDR
         (\c e.
            CL_Expr_app
              (CL_Expr_app
                 (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero]) (CL_Expr_const CL_charName []))
                 (CL_Expr_app (CL_Expr_const CL_charOfNatName [])
                    (CL_Expr_lit (CL_Literal_natVal (CL_Char_toNat c)))))
              e)
         (CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero]) (CL_Expr_const CL_charName []))
         s)
End

(* Lean: ConLeche.etaProjs  ConLeche/Kernel/CoreDefs.lean:710-714 *)
Definition CL_etaProjs_def:
  CL_etaProjs TT b nF = MAP (\j. CL_Expr_proj TT j b) (COUNT_LIST nF)
End

(* Lean: ConLeche.etaFabArgsE  ConLeche/Kernel/CoreDefs.lean:830-834 *)
Definition CL_etaFabArgsE_def:
  CL_etaFabArgsE TT targs major nF = targs ++ CL_etaProjs TT major nF
End

(* Lean: ConLeche.Expr.ioNeutral  ConLeche/Kernel/CoreDefs.lean:37-45 *)
Definition CL_Expr_ioNeutral_def:
  CL_Expr_ioNeutral e <=>
    case CL_Expr_getAppFn e of CL_Expr_lam _ _ => F | CL_Expr_letE _ _ _ => F | CL_Expr_bvar _ => F | _ => T
End

(* Lean: ConLeche.formerResSort  ConLeche/Kernel/CoreDefs.lean:67-73 *)
Definition CL_formerResSort_def:
  CL_formerResSort ty = case CL_Expr_piResult ty of CL_Expr_sort s => SOME s | _ => NONE
End

(* Lean: ConLeche.natOpResult  ConLeche/Kernel/CoreDefs.lean:584-609 *)
Definition CL_natOpResult_def:
  CL_natOpResult c a b =
    if c = CL_natPredName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a - 1)))
    else if c = CL_natAddName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a + b)))
    else if c = CL_natSubName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a - b)))
    else if c = CL_natMulName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a * b)))
    else if c = CL_natPowName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a ** b)))
    else if c = CL_natDivName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a DIV b)))
    else if c = CL_natModName then
      SOME (CL_Expr_lit (CL_Literal_natVal (a MOD b)))
    else if c = CL_natGcdName then
      SOME (CL_Expr_lit (CL_Literal_natVal (gcd a b)))
    else if c = CL_natLandName then
      SOME (CL_Expr_lit (CL_Literal_natVal (CL_Nat_land a b)))
    else if c = CL_natLorName then
      SOME (CL_Expr_lit (CL_Literal_natVal (CL_Nat_lor a b)))
    else if c = CL_natXorName then
      SOME (CL_Expr_lit (CL_Literal_natVal (CL_Nat_xor a b)))
    else if c = CL_natShiftLeftName then
      SOME (CL_Expr_lit (CL_Literal_natVal (CL_Nat_shiftLeft a b)))
    else if c = CL_natShiftRightName then
      SOME (CL_Expr_lit (CL_Literal_natVal (CL_Nat_shiftRight a b)))
    else if c = CL_natBeqName then
      SOME (CL_Expr_const (if a = b then CL_boolTrueName else CL_boolFalseName) [])
    else if c = CL_natBleName then
      SOME (CL_Expr_const (if a <= b then CL_boolTrueName else CL_boolFalseName) [])
    else
      NONE
End

(* Lean: ConLeche.stringTyOk  ConLeche/Kernel/CoreDefs.lean:273-279 *)
Definition CL_stringTyOk_def:
  (CL_stringTyOk (SOME ci) <=>
     NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
     (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)) /\
  (CL_stringTyOk NONE <=> F)
End

(* Lean: ConLeche.charTyOk  ConLeche/Kernel/CoreDefs.lean:281-287 *)
Definition CL_charTyOk_def:
  (CL_charTyOk (SOME ci) <=>
     NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
     (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)) /\
  (CL_charTyOk NONE <=> F)
End

(* Lean: ConLeche.recFireComparands  ConLeche/Kernel/CoreDefs.lean:993-1015 *)
Definition CL_recFireComparands_def:
  CL_recFireComparands (rl:CL_RecRule) cnP lps us cvjLps args rP =
    case rl.fire of
      CL_RecRuleFire_nested lvls pins =>
          (MAP (CL_Level_subst lps us) lvls,
           MAP (\p. CL_Expr_instSpine (TAKE rP args) (rP - 1) (CL_Expr_instantiateLevelParams lps us p))
             pins)
    | CL_RecRuleFire_plain => (MAP (\p. CL_Level_subst lps us (CL_Level_param p)) cvjLps, TAKE cnP args)
    | CL_RecRuleFire_levels lvls => (MAP (CL_Level_subst lps us) lvls, TAKE cnP args)
End

(* Lean: ConLeche.RecRule.iotaReduct  ConLeche/Kernel/CoreDefs.lean:1017-1027 *)
Definition CL_RecRule_iotaReduct_def:
  CL_RecRule_iotaReduct (rl:CL_RecRule) lps us rP vals =
    CL_Expr_instantiateList
      (CL_Expr_instantiateLevelParams lps us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))
      (REVERSE vals)
      0
End

(* Lean: ConLeche.recFireLevelCount  ConLeche/Kernel/CoreDefs.lean:1029-1035 *)
Definition CL_recFireLevelCount_def:
  CL_recFireLevelCount (rl:CL_RecRule) (cvjLps:CL_Name list) =
    case rl.fire of
      CL_RecRuleFire_nested lvls _ => LENGTH lvls
    | CL_RecRuleFire_plain => LENGTH cvjLps
    | CL_RecRuleFire_levels lvls => LENGTH lvls
End

(* Lean: ConLeche.ProjEntry.typeAt  ConLeche/Kernel/CoreDefs.lean:1055-1064 *)
Definition CL_ProjEntry_typeAt_def:
  CL_ProjEntry_typeAt (entry:CL_ProjEntry) us targs pe =
    CL_Expr_instantiateList (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)
      (pe :: REVERSE targs)
      0
End

(* Lean: ConLeche.Expr.isNatSuccApp  ConLeche/Kernel/CoreDefs.lean:48-56 *)
Definition CL_Expr_isNatSuccApp_def:
  (CL_Expr_isNatSuccApp (CL_Expr_app (CL_Expr_const c []) _) <=> c = CL_natSuccName) /\
  (CL_Expr_isNatSuccApp _ <=> F)
End

(* Lean: ConLeche.andRescueSlotsOf  ConLeche/Kernel/CoreDefs.lean:942-952 *)
Definition CL_andRescueSlotsOf_def:
  CL_andRescueSlotsOf (findProjQ:CL_Name -> num -> CL_ProjEntry option) ctor nP <=>
    EVERY
      (\j.
         case findProjQ CL_andName j of
           SOME (e:CL_ProjEntry) => (e.ctor = ctor /\ e.numParams = nP) /\ e.numFields = 2
         | NONE => F)
      (COUNT_LIST 2)
End

(* Lean: ConLeche.isCtorApp  ConLeche/Kernel/CoreDefs.lean:58-65 *)
Definition CL_isCtorApp_def:
  CL_isCtorApp env e <=>
    case CL_Expr_getAppFn e of
      CL_Expr_const c _ =>
          (case CL_Env_findQ env c of SOME (CL_ConstantInfo_ctorInfo _ _ _ _) => T | _ => F)
    | _ => F
End

(* Lean: ConLeche.ctorFamily  ConLeche/Kernel/CoreDefs.lean:97-104 *)
Definition CL_ctorFamily_def:
  CL_ctorFamily (findQ:CL_Name -> CL_ConstantInfo option) (induct:CL_Name) =
    case findQ induct of SOME (CL_ConstantInfo_indInfo cvT caps) => SOME (cvT, caps) | _ => NONE
End

(* Lean: ConLeche.unfoldDefinition  ConLeche/Kernel/CoreDefs.lean:106-125 *)
Definition CL_unfoldDefinition_def:
  CL_unfoldDefinition env e =
    case CL_Expr_getAppFn e of
      CL_Expr_const n us =>
          (case CL_Env_findQ env n of
             SOME (CL_ConstantInfo_defnInfo cv value _) =>
                 (if LENGTH us = LENGTH cv.levelParams then
                    SOME
                      (CL_Expr_mkAppN (CL_Expr_instantiateLevelParams cv.levelParams us value)
                         (CL_Expr_getAppArgs e))
                  else
                    NONE)
           | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.natIndOk  ConLeche/Kernel/CoreDefs.lean:172-176 *)
Definition CL_natIndOk_def:
  (CL_natIndOk (SOME (CL_ConstantInfo_indInfo cv _)) <=>
     NULL cv.levelParams /\ cv.type = CL_Expr_sort (CL_Level_succ CL_Level_zero)) /\
  (CL_natIndOk _ <=> F)
End

(* Lean: ConLeche.natZeroOk  ConLeche/Kernel/CoreDefs.lean:178-182 *)
Definition CL_natZeroOk_def:
  (CL_natZeroOk (SOME (CL_ConstantInfo_ctorInfo cv _ _ _)) <=>
     NULL cv.levelParams /\ cv.type = CL_Expr_const CL_natName []) /\
  (CL_natZeroOk _ <=> F)
End

(* Lean: ConLeche.natSuccOk  ConLeche/Kernel/CoreDefs.lean:184-192 *)
Definition CL_natSuccOk_def:
  (CL_natSuccOk (SOME (CL_ConstantInfo_ctorInfo cv _ _ _)) <=>
     NULL cv.levelParams /\
     (case cv.type of
        CL_Expr_forallE (CL_Expr_const c1 []) (CL_Expr_const c2 []) => c1 = CL_natName /\ c2 = CL_natName
      | _ => F)) /\
  (CL_natSuccOk _ <=> F)
End

(* Lean: ConLeche.natLitSupported  ConLeche/Kernel/CoreDefs.lean:194-199 *)
Definition CL_natLitSupported_def:
  CL_natLitSupported env <=>
    (CL_natIndOk (CL_Env_findQ env CL_natName) /\ CL_natZeroOk (CL_Env_findQ env CL_natZeroName)) /\
    CL_natSuccOk (CL_Env_findQ env CL_natSuccName)
End

(* Lean: ConLeche.natLitStored  ConLeche/Kernel/CoreDefs.lean:201-204 *)
Definition CL_natLitStored_def:
  CL_natLitStored env <=>
    (IS_SOME (CL_Env_findQ env CL_natName) /\ IS_SOME (CL_Env_findQ env CL_natZeroName)) /\
    IS_SOME (CL_Env_findQ env CL_natSuccName)
End

(* Lean: ConLeche.Expr.constsResolve  ConLeche/Kernel/CoreDefs.lean:206-231 *)
Definition CL_Expr_constsResolve_def:
  (CL_Expr_constsResolve env (CL_Expr_bvar _) <=> T) /\
  (CL_Expr_constsResolve env (CL_Expr_sort _) <=> T) /\
  (CL_Expr_constsResolve env (CL_Expr_lit (CL_Literal_natVal _)) <=>
     (IS_SOME (CL_Env_findQ env CL_natName) /\ IS_SOME (CL_Env_findQ env CL_natZeroName)) /\
     IS_SOME (CL_Env_findQ env CL_natSuccName)) /\
  (CL_Expr_constsResolve env (CL_Expr_lit (CL_Literal_strVal _)) <=>
     ((((((((IS_SOME (CL_Env_findQ env CL_natName) /\ IS_SOME (CL_Env_findQ env CL_natZeroName)) /\
            IS_SOME (CL_Env_findQ env CL_natSuccName)) /\
           IS_SOME (CL_Env_findQ env CL_stringName)) /\
          IS_SOME (CL_Env_findQ env CL_stringOfListName)) /\
         IS_SOME (CL_Env_findQ env CL_listName)) /\
        IS_SOME (CL_Env_findQ env CL_listNilName)) /\
       IS_SOME (CL_Env_findQ env CL_listConsName)) /\
      IS_SOME (CL_Env_findQ env CL_charName)) /\
     IS_SOME (CL_Env_findQ env CL_charOfNatName)) /\
  (CL_Expr_constsResolve env (CL_Expr_const n _) <=> IS_SOME (CL_Env_findQ env n)) /\
  (CL_Expr_constsResolve env (CL_Expr_fvar _ ty) <=> CL_Expr_constsResolve env ty) /\
  (CL_Expr_constsResolve env (CL_Expr_app f a) <=>
     CL_Expr_constsResolve env f /\ CL_Expr_constsResolve env a) /\
  (CL_Expr_constsResolve env (CL_Expr_lam ty body) <=>
     CL_Expr_constsResolve env ty /\ CL_Expr_constsResolve env body) /\
  (CL_Expr_constsResolve env (CL_Expr_forallE ty body) <=>
     CL_Expr_constsResolve env ty /\ CL_Expr_constsResolve env body) /\
  (CL_Expr_constsResolve env (CL_Expr_letE ty vall body) <=>
     (CL_Expr_constsResolve env ty /\ CL_Expr_constsResolve env vall) /\ CL_Expr_constsResolve env body) /\
  (CL_Expr_constsResolve env (CL_Expr_proj s _ e) <=>
     IS_SOME (CL_Env_findQ env s) /\ CL_Expr_constsResolve env e)
End

(* Lean: ConLeche.litToCtorIfNat  ConLeche/Kernel/CoreDefs.lean:233-238 *)
Definition CL_litToCtorIfNat_def:
  CL_litToCtorIfNat env (CL_Expr_lit (CL_Literal_natVal n)) =
    (if CL_natLitStored env then CL_natLitToConstructor n else CL_Expr_lit (CL_Literal_natVal n)) /\
  CL_litToCtorIfNat env e = e
End

(* Lean: ConLeche.rawNatLit?  ConLeche/Kernel/CoreDefs.lean:240-245 *)
Definition CL_rawNatLitQ_def:
  CL_rawNatLitQ (CL_Expr_lit (CL_Literal_natVal n)) = SOME n /\
  CL_rawNatLitQ (CL_Expr_const c []) = (if c = CL_natZeroName then SOME 0 else NONE) /\
  CL_rawNatLitQ _ = NONE
End

(* Lean: ConLeche.listTyOk  ConLeche/Kernel/CoreDefs.lean:289-300 *)
Definition CL_listTyOk_def:
  (CL_listTyOk (SOME ci) <=>
     (case (CL_ConstantInfo_toConstantVal ci).levelParams of
        [p] =>
            (case (CL_ConstantInfo_toConstantVal ci).type of
               CL_Expr_forallE (CL_Expr_sort u1) (CL_Expr_sort u2) =>
                   u1 = CL_Level_succ (CL_Level_param p) /\ u2 = CL_Level_succ (CL_Level_param p)
             | _ => F)
      | _ => F)) /\
  (CL_listTyOk NONE <=> F)
End

(* Lean: ConLeche.listNilTyOk  ConLeche/Kernel/CoreDefs.lean:302-313 *)
Definition CL_listNilTyOk_def:
  (CL_listNilTyOk (SOME ci) <=>
     (case (CL_ConstantInfo_toConstantVal ci).levelParams of
        [p] =>
            (case (CL_ConstantInfo_toConstantVal ci).type of
               CL_Expr_forallE (CL_Expr_sort u1) (CL_Expr_app (CL_Expr_const l1 us1) (CL_Expr_bvar 0)) =>
                   (u1 = CL_Level_succ (CL_Level_param p) /\ l1 = CL_listName) /\ us1 = [CL_Level_param p]
             | _ => F)
      | _ => F)) /\
  (CL_listNilTyOk NONE <=> F)
End

(* Lean: ConLeche.listConsTyOk  ConLeche/Kernel/CoreDefs.lean:315-331 *)
Definition CL_listConsTyOk_def:
  (CL_listConsTyOk (SOME ci) <=>
     (case (CL_ConstantInfo_toConstantVal ci).levelParams of
        [p] =>
            (case (CL_ConstantInfo_toConstantVal ci).type of
               CL_Expr_forallE (CL_Expr_sort u1) (CL_Expr_forallE (CL_Expr_bvar 0) (CL_Expr_forallE (CL_Expr_app (CL_Expr_const l1 us1) (CL_Expr_bvar 1)) (CL_Expr_app (CL_Expr_const l2 us2) (CL_Expr_bvar 2)))) =>
                   (((u1 = CL_Level_succ (CL_Level_param p) /\ l1 = CL_listName) /\ l2 = CL_listName) /\
                    us1 = [CL_Level_param p]) /\
                   us2 = [CL_Level_param p]
             | _ => F)
      | _ => F)) /\
  (CL_listConsTyOk NONE <=> F)
End

(* Lean: ConLeche.charOfNatTyOk  ConLeche/Kernel/CoreDefs.lean:333-342 *)
Definition CL_charOfNatTyOk_def:
  (CL_charOfNatTyOk (SOME ci) <=>
     NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
     (case (CL_ConstantInfo_toConstantVal ci).type of
        CL_Expr_forallE (CL_Expr_const c1 []) (CL_Expr_const c2 []) => c1 = CL_natName /\ c2 = CL_charName
      | _ => F)) /\
  (CL_charOfNatTyOk NONE <=> F)
End

(* Lean: ConLeche.stringOfListTyOk  ConLeche/Kernel/CoreDefs.lean:344-354 *)
Definition CL_stringOfListTyOk_def:
  (CL_stringOfListTyOk (SOME ci) <=>
     NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
     (case (CL_ConstantInfo_toConstantVal ci).type of
        CL_Expr_forallE (CL_Expr_app (CL_Expr_const l1 us1) (CL_Expr_const c1 [])) (CL_Expr_const c2 []) =>
            ((l1 = CL_listName /\ us1 = [CL_Level_zero]) /\ c1 = CL_charName) /\ c2 = CL_stringName
      | _ => F)) /\
  (CL_stringOfListTyOk NONE <=> F)
End

(* Lean: ConLeche.strLitSupported  ConLeche/Kernel/CoreDefs.lean:356-370 *)
Definition CL_strLitSupported_def:
  CL_strLitSupported env <=>
    ((((((CL_natLitSupported env /\ CL_stringTyOk (CL_Env_findQ env CL_stringName)) /\
         CL_stringOfListTyOk (CL_Env_findQ env CL_stringOfListName)) /\
        CL_listTyOk (CL_Env_findQ env CL_listName)) /\
       CL_listNilTyOk (CL_Env_findQ env CL_listNilName)) /\
      CL_listConsTyOk (CL_Env_findQ env CL_listConsName)) /\
     CL_charTyOk (CL_Env_findQ env CL_charName)) /\
    CL_charOfNatTyOk (CL_Env_findQ env CL_charOfNatName)
End

(* Lean: ConLeche.strLitStored  ConLeche/Kernel/CoreDefs.lean:372-377 *)
Definition CL_strLitStored_def:
  CL_strLitStored env <=>
    ((((((CL_natLitStored env /\ IS_SOME (CL_Env_findQ env CL_stringName)) /\
         IS_SOME (CL_Env_findQ env CL_stringOfListName)) /\
        IS_SOME (CL_Env_findQ env CL_listName)) /\
       IS_SOME (CL_Env_findQ env CL_listNilName)) /\
      IS_SOME (CL_Env_findQ env CL_listConsName)) /\
     IS_SOME (CL_Env_findQ env CL_charName)) /\
    IS_SOME (CL_Env_findQ env CL_charOfNatName)
End

(* Lean: ConLeche.litShapeOk  ConLeche/Kernel/CoreDefs.lean:379-395 *)
Definition CL_litShapeOk_def:
  CL_litShapeOk c <=>
    if CL_ConstantInfo_name c = CL_natName then
      CL_natIndOk
        (SOME
           (CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal c)
              <| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |>))
    else if CL_ConstantInfo_name c = CL_natZeroName then
      CL_natZeroOk (SOME (CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal c) 0 0 CL_natName))
    else if CL_ConstantInfo_name c = CL_natSuccName then
      CL_natSuccOk (SOME (CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal c) 0 1 CL_natName))
    else if CL_ConstantInfo_name c = CL_stringName then
      CL_stringTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_stringOfListName then
      CL_stringOfListTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_listName then
      CL_listTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_listNilName then
      CL_listNilTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_listConsName then
      CL_listConsTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_charName then
      CL_charTyOk (SOME c)
    else if CL_ConstantInfo_name c = CL_charOfNatName then
      CL_charOfNatTyOk (SOME c)
    else
      T
End

(* Lean: ConLeche.piResidual  ConLeche/Kernel/CoreDefs.lean:703-708 *)
Definition CL_piResidual_def:
  CL_piResidual e [] = SOME e /\
  CL_piResidual (CL_Expr_forallE _ b) (a :: ass) = CL_piResidual (CL_Expr_instantiate1 b a 0) ass /\
  CL_piResidual _ (_ :: _) = NONE
End

(* Lean: ConLeche.openPisAtFvars  ConLeche/Kernel/CoreDefs.lean:846-856 *)
Definition CL_openPisAtFvars_def:
  CL_openPisAtFvars 0 e _ = SOME ([], e) /\
  CL_openPisAtFvars (SUC n) (CL_Expr_forallE dom body) i =
    (let fv = CL_Expr_fvar i dom in
     case CL_openPisAtFvars n (CL_Expr_instantiate1 body fv 0) (i + 1) of
       SOME (fvs, e) => SOME (fv :: fvs, e)
     | NONE => NONE) /\
  CL_openPisAtFvars (SUC _) _ _ = NONE
End

(* Lean: ConLeche.iotaNoCert  ConLeche/Kernel/CoreDefs.lean:1043-1053 *)
Definition CL_iotaNoCert_def:
  CL_iotaNoCert (findQ:CL_Name -> CL_ConstantInfo option) (isK:bool) (induct:CL_Name) (n:num) <=>
    isK \/
    (case CL_ctorFamily findQ induct of
       SOME ((cvT:CL_ConstantVal), caps) => caps.neverZero /\ LENGTH cvT.levelParams = n
     | NONE => F)
End

(* Lean: ConLeche.etaCtorPartial  ConLeche/Kernel/CoreDefs.lean:729-752 *)
Definition CL_etaCtorPartial_def:
  CL_etaCtorPartial env a =
    case CL_Expr_getAppFn a of
      CL_Expr_const c _ =>
          (case CL_Env_findQ env c of
             SOME (CL_ConstantInfo_ctorInfo _ cnP cnF TT) =>
                 (if LENGTH (CL_Expr_getAppArgs a) < cnP + cnF then
                    case CL_Env_findQ env TT of
                      SOME (CL_ConstantInfo_indInfo _ caps) =>
                          (case CL_Env_findTableQ env TT of
                             SOME (tbl:CL_ProjTable) =>
                                 (if caps.eta /\ tbl.ctor = c then
                                    SOME (cnP + cnF - LENGTH (CL_Expr_getAppArgs a))
                                  else
                                    NONE)
                           | NONE => NONE)
                    | _ => NONE
                  else
                    NONE)
           | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.etaRescueTable?  ConLeche/Kernel/CoreDefs.lean:958-975 *)
Definition CL_etaRescueTableQ_def:
  CL_etaRescueTableQ (SOME (tbl:CL_ProjTable)) ctor (cvj:CL_ConstantVal) (cvT:CL_ConstantVal) caps =
    (if ((caps.eta /\ tbl.ctor = ctor) /\ cvj.levelParams = cvT.levelParams) /\ ctor <> CL_andIntroName then
       SOME tbl
     else
       NONE) /\
  CL_etaRescueTableQ NONE ctor (cvj:CL_ConstantVal) (cvT:CL_ConstantVal) caps = NONE
End

(* Lean: ConLeche.andRescueSlots  ConLeche/Kernel/CoreDefs.lean:954-956 *)
Definition CL_andRescueSlots_def:
  CL_andRescueSlots env ctor nP <=> CL_andRescueSlotsOf (CL_Env_findProjQ env) ctor nP
End

(* Lean: ConLeche.Expr.hasLooseBVarB  ConLeche/Kernel/CoreDefs.lean:873-891 *)
Definition CL_Expr_hasLooseBVarB_def:
  CL_Expr_hasLooseBVarB i e <=>
    if CL_Expr_bvarB e <= i then
      F
    else
      case e of
        CL_Expr_bvar j => i = j
      | CL_Expr_fvar _ _ => F
      | CL_Expr_sort _ => F
      | CL_Expr_const _ _ => F
      | CL_Expr_lit _ => F
      | CL_Expr_app f a => CL_Expr_hasLooseBVarB i f \/ CL_Expr_hasLooseBVarB i a
      | CL_Expr_lam ty b => CL_Expr_hasLooseBVarB i ty \/ CL_Expr_hasLooseBVarB (i + 1) b
      | CL_Expr_forallE ty b => CL_Expr_hasLooseBVarB i ty \/ CL_Expr_hasLooseBVarB (i + 1) b
      | CL_Expr_letE t v b =>
            (CL_Expr_hasLooseBVarB i t \/ CL_Expr_hasLooseBVarB i v) \/ CL_Expr_hasLooseBVarB (i + 1) b
      | CL_Expr_proj _ _ e1 => CL_Expr_hasLooseBVarB i e1
End

(* Lean: ConLeche.structUsedLater  ConLeche/Kernel/CoreDefs.lean:893-900 *)
Definition CL_structUsedLater_def:
  CL_structUsedLater cty nP j <=>
    case CL_Expr_stripPis (nP + j + 1) cty of SOME (_, rest) => CL_Expr_hasLooseBVarB 0 rest | NONE => F
End

(* Lean: ConLeche.projGuardRowsGo  ConLeche/Kernel/CoreDefs.lean:902-920 *)
Definition CL_projGuardRowsGo_def:
  CL_projGuardRowsGo 0 d (CL_Expr_forallE dom _) = SOME [(d, dom)] /\
  CL_projGuardRowsGo (SUC k) d (CL_Expr_forallE dom body) =
    (if CL_Expr_hasLooseBVarB 0 body then
       case CL_projGuardRowsGo k (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) of
         SOME rows => SOME ((d, dom) :: rows)
       | NONE => NONE
     else
       CL_projGuardRowsGo k (d + 1) body) /\
  CL_projGuardRowsGo _ _ _ = NONE
End

(* Lean: ConLeche.projGuardRows  ConLeche/Kernel/CoreDefs.lean:922-940 *)
Definition CL_projGuardRows_def:
  CL_projGuardRows findQ (entry:CL_ProjEntry) us =
    case findQ entry.ctor of
      SOME ci =>
          (let cv = CL_ConstantInfo_toConstantVal ci in
           case CL_openPisAtFvars entry.numParams (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) 0 of
             SOME (_, r) => CL_projGuardRowsGo entry.idx entry.numParams r
           | NONE => NONE)
    | NONE => NONE
End

(* Lean: ConLeche.unitFieldTele  ConLeche/Kernel/CoreDefs.lean:793-799 *)
Definition CL_unitFieldTele_def:
  CL_unitFieldTele cty nP targs =
    OPTION_MAP (\body. CL_Expr_instantiateList body (REVERSE targs) 0) (CL_Expr_peelPis nP cty)
End

(* Lean: ConLeche.unitLikeShape  ConLeche/Kernel/CoreDefs.lean:801-828 *)
Definition CL_unitLikeShape_def:
  CL_unitLikeShape env w =
    case CL_Expr_getAppFn w of
      CL_Expr_const SS us =>
          (case CL_Env_findQ env SS of
             SOME (CL_ConstantInfo_indInfo cvS caps) =>
                 (if caps.eta /\ LENGTH us = LENGTH cvS.levelParams then
                    case CL_Env_findTableQ env SS of
                      SOME (tbl:CL_ProjTable) =>
                          (if LENGTH (CL_Expr_getAppArgs w) = tbl.numParams then
                             case CL_Env_findQ env tbl.ctor of
                               SOME (CL_ConstantInfo_ctorInfo cvC _ _ _) =>
                                   OPTION_MAP (\tele. (tele, tbl.numFields))
                                     (CL_unitFieldTele
                                        (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type)
                                        tbl.numParams
                                        (CL_Expr_getAppArgs w))
                             | _ => NONE
                           else
                             NONE)
                    | NONE => NONE
                  else
                    NONE)
           | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.formerZ  ConLeche/Kernel/CoreDefs.lean:79-85 *)
Definition CL_formerZ_def:
  CL_formerZ (cvT:CL_ConstantVal) =
    case CL_formerResSort cvT.type of SOME s => CL_Level_zeronessOf s | NONE => CL_PropWhen_ifAllZero []
End

(* Lean: ConLeche.formerNeverZero  ConLeche/Kernel/CoreDefs.lean:87-95 *)
Definition CL_formerNeverZero_def:
  CL_formerNeverZero (cvT:CL_ConstantVal) us <=>
    CL_PropWhen_isNever (CL_Level_substPW cvT.levelParams us (CL_formerZ cvT))
End
