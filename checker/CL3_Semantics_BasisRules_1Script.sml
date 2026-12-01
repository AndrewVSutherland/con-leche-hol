Theory CL3_Semantics_BasisRules_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Eq CLT_Kernel_Basis_Names
  CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_EnvPreds
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_EnvPreds_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.natRecZeroRule  Semantics_BasisRules.lean:17 *)
Definition CL_Semantics_natRecZeroRule_def:
  (CL_Semantics_natRecZeroRule : CL_RecRule) =
    (<| ctor := CL_natZeroName ; nfields := 0 ; fire := CL_RecRuleFire_plain ; rhs := CL_Expr_lam (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_sort (CL_Level_param CL_uN))) (CL_Expr_lam (CL_Expr_app (CL_Expr_bvar 0) (CL_Expr_const CL_natZeroName [])) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_forallE (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0)) (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_bvar 1))))) (CL_Expr_bvar 1))) |> : CL_RecRule)
End
(* Lean: ConLeche.Semantics.natRecSuccRule  Semantics_BasisRules.lean:32 *)
Definition CL_Semantics_natRecSuccRule_def:
  (CL_Semantics_natRecSuccRule : CL_RecRule) =
    (<| ctor := CL_natSuccName ; nfields := 1 ; fire := CL_RecRuleFire_plain ; rhs := CL_Expr_lam (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_sort (CL_Level_param CL_uN))) (CL_Expr_lam (CL_Expr_app (CL_Expr_bvar 0) (CL_Expr_const CL_natZeroName [])) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_forallE (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0)) (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_bvar 1))))) (CL_Expr_lam (CL_Expr_const CL_natName []) (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)) (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const (CL_Name_str CL_natName (CL_Str "rec")) [CL_Level_param CL_uN]) (CL_Expr_bvar 3)) (CL_Expr_bvar 2)) (CL_Expr_bvar 1)) (CL_Expr_bvar 0)))))) |> : CL_RecRule)
End
(* Lean: ConLeche.Semantics.natRecA_eq  Semantics_BasisRules.lean:50 *)
Theorem CL_Semantics_natRecA_eq:
  CL_natRecA =
    CL_ConstantInfo_recInfo (CL_ConstantInfo_toConstantVal CL_natRecA) 3 3 F
      [CL_Semantics_natRecZeroRule; CL_Semantics_natRecSuccRule]
Proof
  simp [CL_natRecA_def, CL_ConstantInfo_toConstantVal_def,
        CL_Semantics_natRecZeroRule_def, CL_Semantics_natRecSuccRule_def,
        CL_natT_def, CL_natRecMotive_def,
        CL_natRecSucc_def, CL_BasisDSL_rule_def,
        CL_BasisDSL_lm_def, CL_BasisDSL_pi_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_ap2_def,
        CL_BasisDSL_ap4_def, CL_BasisDSL_u_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def,
        CL_uN_def]
QED
(* Lean: ConLeche.Semantics.quotIndRule  Semantics_BasisRules.lean:56 *)
Definition CL_Semantics_quotIndRule_def:
  (CL_Semantics_quotIndRule : CL_RecRule) =
    (<| ctor := CL_quotMkName ; nfields := 1 ; fire := CL_RecRuleFire_levels [CL_Level_param CL_uN] ; rhs := CL_Expr_lam (CL_Expr_sort (CL_Level_param CL_uN)) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 0) (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_sort CL_Level_zero))) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param CL_uN]) (CL_Expr_bvar 1)) (CL_Expr_bvar 0)) (CL_Expr_sort CL_Level_zero)) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 2) (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotMkName [CL_Level_param CL_uN]) (CL_Expr_bvar 3)) (CL_Expr_bvar 2)) (CL_Expr_bvar 0)))) (CL_Expr_lam (CL_Expr_bvar 3) (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)))))) |> : CL_RecRule)
End
(* Lean: ConLeche.Semantics.quotLiftRule  Semantics_BasisRules.lean:77 *)
Definition CL_Semantics_quotLiftRule_def:
  (CL_Semantics_quotLiftRule : CL_RecRule) =
    (<| ctor := CL_quotMkName ; nfields := 1 ; fire := CL_RecRuleFire_levels [CL_Level_param CL_uN] ; rhs := CL_Expr_lam (CL_Expr_sort (CL_Level_param CL_uN)) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 0) (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_sort CL_Level_zero))) (CL_Expr_lam (CL_Expr_sort (CL_Level_param CL_vN)) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 2) (CL_Expr_bvar 1)) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 3) (CL_Expr_forallE (CL_Expr_bvar 4) (CL_Expr_forallE (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 4) (CL_Expr_bvar 1)) (CL_Expr_bvar 0)) (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param CL_vN]) (CL_Expr_bvar 4)) (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 2))) (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 1)))))) (CL_Expr_lam (CL_Expr_bvar 4) (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0))))))) |> : CL_RecRule)
End
(* Lean: ConLeche.Semantics.eqRecRule  Semantics_BasisRules.lean:99 *)
Definition CL_Semantics_eqRecRule_def:
  (CL_Semantics_eqRecRule : CL_RecRule) =
    (<| ctor := CL_eqReflName ; nfields := 0 ; fire := CL_RecRuleFire_plain ; rhs := CL_Expr_lam (CL_Expr_sort (CL_Level_param CL_uN)) (CL_Expr_lam (CL_Expr_bvar 0) (CL_Expr_lam (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_forallE (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param CL_uN]) (CL_Expr_bvar 2)) (CL_Expr_bvar 1)) (CL_Expr_bvar 0)) (CL_Expr_sort (CL_Level_param CL_u1N)))) (CL_Expr_lam (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 0) (CL_Expr_bvar 1)) (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqReflName [CL_Level_param CL_uN]) (CL_Expr_bvar 2)) (CL_Expr_bvar 1))) (CL_Expr_bvar 0)))) |> : CL_RecRule)
End
(* Lean: ConLeche.Semantics.quotIndA_eq  Semantics_BasisRules.lean:117 *)
Theorem CL_Semantics_quotIndA_eq:
  CL_quotIndA =
    CL_ConstantInfo_recInfo (CL_ConstantInfo_toConstantVal CL_quotIndA) 4 4 F [CL_Semantics_quotIndRule]
Proof
  simp [CL_quotIndA_def, CL_ConstantInfo_toConstantVal_def,
        CL_Semantics_quotIndRule_def, CL_quotRel_def,
        CL_quotIndMotive_def, CL_quotIndMk_def,
        CL_BasisDSL_ruleAt_def, CL_BasisDSL_lm_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def,
        CL_BasisDSL_bn_def, CL_uN_def]
QED
(* Lean: ConLeche.Semantics.quotLiftA_eq  Semantics_BasisRules.lean:122 *)
Theorem CL_Semantics_quotLiftA_eq:
  CL_quotLiftA =
    CL_ConstantInfo_recInfo (CL_ConstantInfo_toConstantVal CL_quotLiftA) 5 5 F [CL_Semantics_quotLiftRule]
Proof
  simp [CL_quotLiftA_def, CL_ConstantInfo_toConstantVal_def,
        CL_Semantics_quotLiftRule_def, CL_quotRel_def,
        CL_quotLiftF_def, CL_quotLiftH_def,
        CL_BasisDSL_ruleAt_def, CL_BasisDSL_lm_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_u_def, CL_BasisDSL_v_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_vN_def,
        CL_BasisDSL_bn_def, CL_uN_def,
        CL_vN_def]
QED
(* Lean: ConLeche.Semantics.eqRecA_eq  Semantics_BasisRules.lean:127 *)
Theorem CL_Semantics_eqRecA_eq:
  CL_eqRecA =
    CL_ConstantInfo_recInfo (CL_ConstantInfo_toConstantVal CL_eqRecA) 5 4 T [CL_Semantics_eqRecRule]
Proof
  simp [CL_eqRecA_def, CL_ConstantInfo_toConstantVal_def,
        CL_Semantics_eqRecRule_def, CL_eqRecMotive_def,
        CL_BasisDSL_rule_def, CL_BasisDSL_lmI_def,
        CL_BasisDSL_lm_def, CL_BasisDSL_pi_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_ap2_def,
        CL_BasisDSL_ap3_def, CL_BasisDSL_u_def,
        CL_BasisDSL_u1_def, CL_BasisDSL_uN_def,
        CL_BasisDSL_u1N_def, CL_BasisDSL_bn_def,
        CL_uN_def, CL_u1N_def]
QED
