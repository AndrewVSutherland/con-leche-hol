Theory CL3_Verify_InstLevels_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.piResult_instantiateLevelParams  Verify_InstLevels.lean:88 *)
Theorem CL_Expr_piResult_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_piResult (CL_Expr_instantiateLevelParams ks us e) =
      CL_Expr_instantiateLevelParams ks us (CL_Expr_piResult e)
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_piResult_def]
QED

(* Lean: ConLeche.Expr.allLevelParamsDefined_instantiate1  Verify_InstLevels.lean:122 *)
Theorem CL_Expr_allLevelParamsDefined_instantiate1:
  !(ps:CL_Name list) (d:num) (ty:CL_Expr).
    CL_Expr_allLevelParamsDefined ps ty ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_allLevelParamsDefined ps e ==>
       CL_Expr_allLevelParamsDefined ps (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  rw [CL_Expr_instantiate1_def, CL_Expr_allLevelParamsDefined_def] >>
  fs [CL_Expr_allLevelParamsDefined_def]
QED

(* Lean: ConLeche.instantiateLevelParams_mkAppN  Verify_InstLevels.lean:136 *)
Theorem CL_instantiateLevelParams_mkAppN:
  !(ks:CL_Name list) (us:CL_Level list) (xs:CL_Expr list) (h:CL_Expr).
    CL_Expr_instantiateLevelParams ks us (CL_Expr_mkAppN h xs) =
      CL_Expr_mkAppN (CL_Expr_instantiateLevelParams ks us h)
        (MAP (\(x:CL_Expr). CL_Expr_instantiateLevelParams ks us x) xs)
Proof
  rpt gen_tac >> qid_spec_tac `h` >> Induct_on `xs` >>
  simp [CL_Expr_mkAppN_def, CL_Expr_instantiateLevelParams_def]
QED

Theorem instlevels_subst_go_self[local]:
  !ks n. CL_Level_subst_go ks (MAP CL_Level_param ks) n = CL_Level_param n
Proof
  Induct >> rw [CL_Level_subst_go_def]
QED

(* Lean: ConLeche.Level.subst_param_self  Verify_InstLevels.lean:148 *)
Theorem CL_Level_subst_param_self:
  !(ks:CL_Name list) (l:CL_Level). CL_Level_subst ks (MAP CL_Level_param ks) l = l
Proof
  gen_tac >> Induct >> simp [CL_Level_subst_def, instlevels_subst_go_self]
QED

Theorem instlevels_map_subst_self[local]:
  !ks us. MAP (CL_Level_subst ks (MAP CL_Level_param ks)) us = us
Proof
  gen_tac >> Induct >> simp [CL_Level_subst_param_self]
QED

(* Lean: ConLeche.Expr.instantiateLevelParams_self  Verify_InstLevels.lean:170 *)
Theorem CL_Expr_instantiateLevelParams_self:
  !(ks:CL_Name list) (e:CL_Expr). CL_Expr_instantiateLevelParams ks (MAP CL_Level_param ks) e = e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_param_self,
        instlevels_map_subst_self]
QED
