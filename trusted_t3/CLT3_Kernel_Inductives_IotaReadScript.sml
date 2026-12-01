Theory CLT3_Kernel_Inductives_IotaRead
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecRule.ctorLevels  ConLeche/Kernel/Inductives/IotaRead.lean:50-58 *)
Definition CL_RecRule_ctorLevels_def:
  CL_RecRule_ctorLevels (rl:CL_RecRule) ctorLps =
    case rl.fire of
      CL_RecRuleFire_nested lvls _ => lvls
    | CL_RecRuleFire_levels lvls => lvls
    | CL_RecRuleFire_plain => MAP CL_Level_param ctorLps
End

(* Lean: ConLeche.RecRule.iotaParams  ConLeche/Kernel/Inductives/IotaRead.lean:60-66 *)
Definition CL_RecRule_iotaParams_def:
  CL_RecRule_iotaParams (rl:CL_RecRule) rP cnP =
    case rl.fire of
      CL_RecRuleFire_nested _ pins => pins
    | _ => MAP (\i. CL_Expr_bvar (rP - 1 - i)) (COUNT_LIST (MIN cnP rP))
End

(* Lean: ConLeche.Expr.lvlEq  ConLeche/Kernel/Inductives/IotaRead.lean:99-112 *)
Definition CL_Expr_lvlEq_def:
  CL_Expr_lvlEq a b <=>
    a = b \/
    (case (a, b) of
       (CL_Expr_sort u, CL_Expr_sort v) => CL_Level_isEquiv u v = SOME T
     | (CL_Expr_const n us, CL_Expr_const m vs) => n = m /\ CL_Level_isEquivList us vs = SOME T
     | (CL_Expr_app f a1, CL_Expr_app g b1) => CL_Expr_lvlEq f g /\ CL_Expr_lvlEq a1 b1
     | (CL_Expr_lam t b1, CL_Expr_lam t' b') => CL_Expr_lvlEq t t' /\ CL_Expr_lvlEq b1 b'
     | (CL_Expr_forallE t b1, CL_Expr_forallE t' b') => CL_Expr_lvlEq t t' /\ CL_Expr_lvlEq b1 b'
     | (CL_Expr_letE t v b1, CL_Expr_letE t' v' b') =>
           (CL_Expr_lvlEq t t' /\ CL_Expr_lvlEq v v') /\ CL_Expr_lvlEq b1 b'
     | (CL_Expr_proj s i e, CL_Expr_proj s' i' e') => (s = s' /\ i = i') /\ CL_Expr_lvlEq e e'
     | (_, _) => F)
End

(* Lean: ConLeche.annWitness  ConLeche/Kernel/Inductives/IotaRead.lean:120-127 *)
Definition CL_annWitness_def:
  (CL_annWitness findQ (CL_Expr_const n []) <=>
     (case findQ (CL_Name_str n (CL_Str "missing")) of
        SOME c =>
            (CL_ConstantInfo_toConstantVal c).type = CL_Expr_const n [] /\
            NULL (CL_ConstantInfo_toConstantVal c).levelParams
      | NONE => F)) /\
  (CL_annWitness findQ _ <=> F)
End

(* Lean: ConLeche.annIdentVal  ConLeche/Kernel/Inductives/IotaRead.lean:129-134 *)
Definition CL_annIdentVal_def:
  (CL_annIdentVal findQ [p] (SUC 0) (CL_Expr_lam (CL_Expr_sort (CL_Level_param p')) (CL_Expr_bvar 0)) <=>
     p = p') /\
  (CL_annIdentVal findQ [p] (SUC (SUC 0))
     (CL_Expr_lam (CL_Expr_sort (CL_Level_param p')) (CL_Expr_lam D (CL_Expr_bvar (SUC 0)))) <=>
     p = p' /\ (D = CL_Expr_bvar 0 \/ CL_annWitness findQ D)) /\
  (CL_annIdentVal findQ _ _ _ <=> F)
End

(* Lean: ConLeche.annIdent  ConLeche/Kernel/Inductives/IotaRead.lean:136-145 *)
Definition CL_annIdent_def:
  CL_annIdent findQ n arity <=>
    case findQ n of
      SOME (CL_ConstantInfo_defnInfo cv v _) => CL_annIdentVal findQ cv.levelParams arity v
    | _ => F
End

(* Lean: ConLeche.autoParamName  ConLeche/Kernel/Inductives/IotaRead.lean:116-116 *)
Definition CL_autoParamName_def:
  CL_autoParamName = CL_Name_str CL_Name_anonymous (CL_Str "autoParam")
End

(* Lean: ConLeche.optParamName  ConLeche/Kernel/Inductives/IotaRead.lean:114-115 *)
Definition CL_optParamName_def:
  CL_optParamName = CL_Name_str CL_Name_anonymous (CL_Str "optParam")
End

(* Lean: ConLeche.outParamName  ConLeche/Kernel/Inductives/IotaRead.lean:117-117 *)
Definition CL_outParamName_def:
  CL_outParamName = CL_Name_str CL_Name_anonymous (CL_Str "outParam")
End

(* Lean: ConLeche.semiOutParamName  ConLeche/Kernel/Inductives/IotaRead.lean:118-118 *)
Definition CL_semiOutParamName_def:
  CL_semiOutParamName = CL_Name_str CL_Name_anonymous (CL_Str "semiOutParam")
End

(* Lean: ConLeche.annEq  ConLeche/Kernel/Inductives/IotaRead.lean:147-158 *)
Definition CL_annEq_def:
  (CL_annEq findQ s (CL_Expr_app (CL_Expr_app (CL_Expr_const n [head]) a) a1) <=>
     CL_Expr_lvlEq s (CL_Expr_app (CL_Expr_app (CL_Expr_const n [head]) a) a1) \/
     ((n = CL_optParamName \/ n = CL_autoParamName) /\ CL_annIdent findQ n 2) /\ CL_annEq findQ s a) /\
  (CL_annEq findQ s (CL_Expr_app (CL_Expr_const n [head]) a) <=>
     CL_Expr_lvlEq s (CL_Expr_app (CL_Expr_const n [head]) a) \/
     ((n = CL_outParamName \/ n = CL_semiOutParamName) /\ CL_annIdent findQ n 1) /\ CL_annEq findQ s a) /\
  (CL_annEq findQ s c <=> CL_Expr_lvlEq s c)
End

(* Lean: ConLeche.listRel  ConLeche/Kernel/Inductives/IotaRead.lean:160-164 *)
Definition CL_listRel_def:
  (CL_listRel r [] [] <=> T) /\
  (CL_listRel r (a :: ass) (b :: bs) <=> r a b /\ CL_listRel r ass bs) /\
  (CL_listRel r _ _ <=> F)
End
