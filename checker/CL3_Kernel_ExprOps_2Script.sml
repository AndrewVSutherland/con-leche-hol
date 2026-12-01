Theory CL3_Kernel_ExprOps_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_Kernel_ExprOps_1 CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_Expr_1 CL3_Kernel_Expr_2 CL3_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasLevelParam  Kernel_ExprOps.lean:1039 *)
Definition CL_Expr_hasLevelParam_def:
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_bvar _) <=> F) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_lit _) <=> F) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_sort u) <=> CL_Level_hasParam u) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_const _ us) <=> EXISTS CL_Level_hasParam us) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_fvar _ ty) <=> CL_Expr_hasLevelParam ty) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_app f a) <=>
     CL_Expr_hasLevelParam f \/ CL_Expr_hasLevelParam a) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_lam ty body) <=>
     CL_Expr_hasLevelParam ty \/ CL_Expr_hasLevelParam body) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_forallE ty body) <=>
     CL_Expr_hasLevelParam ty \/ CL_Expr_hasLevelParam body) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_letE ty vall body) <=>
     (CL_Expr_hasLevelParam ty \/ CL_Expr_hasLevelParam vall) \/ CL_Expr_hasLevelParam body) /\
  ((CL_Expr_hasLevelParam : CL_Expr -> bool) (CL_Expr_proj _ _ e) <=> CL_Expr_hasLevelParam e)
End

Theorem CL_Expr_no_param_subst_list[local]:
  !ks us vs. ~EXISTS CL_Level_hasParam vs ==>
    MAP (CL_Level_subst ks us) vs = vs
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Level_subst_eq_self]
QED

(* Lean: ConLeche.Expr.instantiateLevelParams_eq_self  Kernel_ExprOps.lean:1056 *)
Theorem CL_Expr_instantiateLevelParams_eq_self:
  !(ks:CL_Name list) (us:CL_Level list) (x:CL_Expr).
    ~CL_Expr_hasLevelParam x ==> CL_Expr_instantiateLevelParams ks us x = x
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Expr_hasLevelParam_def, CL_Expr_instantiateLevelParams_def,
        CL_Level_subst_eq_self, CL_Expr_no_param_subst_list]
QED

(* Lean: ConLeche.Expr.Expr.levelHasParam_eq  Kernel_ExprOps.lean:1106 *)
Theorem CL_Expr_Expr_levelHasParam_eq:
  !(u:CL_Level). CL_levelHasParam u <=> CL_Level_hasParam u
Proof
  Induct >> simp [CL_levelHasParam_def, CL_Level_hasParam_def]
QED

(* Lean: ConLeche.Expr.Expr.levelsHaveParam_eq  Kernel_ExprOps.lean:1113 *)
Theorem CL_Expr_Expr_levelsHaveParam_eq:
  !(us:CL_Level list). CL_levelsHaveParam us <=> EXISTS CL_Level_hasParam us
Proof
  Induct >> simp [CL_levelsHaveParam_def, CL_Expr_Expr_levelHasParam_eq]
QED

(* Lean: ConLeche.Expr.Expr.hasLP_eq  Kernel_ExprOps.lean:1122 *)
Theorem CL_Expr_Expr_hasLP_eq:
  !(e:CL_Expr). CL_Expr_hasLP e <=> CL_Expr_hasLevelParam e
Proof
  Induct >>
  simp [CL_Expr_hasLevelParam_def, CL_Expr_Expr_levelHasParam_eq,
        CL_Expr_Expr_levelsHaveParam_eq, CL_Expr_hasLP_bvar,
        CL_Expr_hasLP_fvar, CL_Expr_hasLP_sort, CL_Expr_hasLP_const,
        CL_Expr_hasLP_app, CL_Expr_hasLP_lam, CL_Expr_hasLP_forallE,
        CL_Expr_hasLP_letE, CL_Expr_hasLP_proj, CL_Expr_hasLP_lit]
QED

Theorem CL_Expr_no_param_defined_list[local]:
  !params vs. ~EXISTS CL_Level_hasParam vs ==>
    EVERY (CL_Level_allParamsDefined params) vs
Proof
  gen_tac >> Induct >> simp [CL_Level_allParamsDefined_of_not_hasParam]
QED

(* Lean: ConLeche.Expr.allLevelParamsDefined_of_not_hasLevelParam  Kernel_ExprOps.lean:1128 *)
Theorem CL_Expr_allLevelParamsDefined_of_not_hasLevelParam:
  !(params:CL_Name list) (x:CL_Expr). ~CL_Expr_hasLevelParam x ==> CL_Expr_allLevelParamsDefined params x
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_hasLevelParam_def, CL_Expr_allLevelParamsDefined_def,
        CL_Level_allParamsDefined_of_not_hasParam, CL_Expr_no_param_defined_list]
QED
