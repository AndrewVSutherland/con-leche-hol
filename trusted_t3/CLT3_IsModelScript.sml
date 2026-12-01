Theory CLT3_IsModel
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_IotaEq CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.field  ConLeche/IsModel.lean:99-102 *)
Definition CL_field_def:
  CL_field L 0 p = CL_SetTheory_sfst L p /\
  CL_field L (SUC i) p = CL_field L i (CL_SetTheory_ssnd L p)
End

(* Lean: ConLeche.natLitVal  ConLeche/IsModel.lean:112-115 *)
Definition CL_natLitVal_def:
  (CL_natLitVal : 'V CL_SetTheory_ops -> (CL_Name -> num list -> 'V) -> num -> 'V) L model 0 =
    model CL_natZeroName [] /\
  (CL_natLitVal : 'V CL_SetTheory_ops -> (CL_Name -> num list -> 'V) -> num -> 'V) L model (SUC n) =
    CL_SetTheory_app L (model CL_natSuccName []) (CL_natLitVal L model n)
End

(* Lean: ConLeche.push  ConLeche/IsModel.lean:93-97 *)
Definition CL_push_def:
  CL_push x rho 0 = x /\
  CL_push x rho (SUC i) = rho i
End

(* Lean: ConLeche.strLitVal  ConLeche/IsModel.lean:117-125 *)
Definition CL_strLitVal_def:
  CL_strLitVal L model s =
    CL_SetTheory_app L (model CL_stringOfListName [])
      (FOLDR
         (\c acc.
            CL_SetTheory_app L
              (CL_SetTheory_app L (CL_SetTheory_app L (model CL_listConsName [0]) (model CL_charName []))
                 (CL_SetTheory_app L (model CL_charOfNatName []) (CL_natLitVal L model (CL_Char_toNat c))))
              acc)
         (CL_SetTheory_app L (model CL_listNilName [0]) (model CL_charName []))
         s)
End

(* Lean: ConLeche.Expr.eval  ConLeche/IsModel.lean:127-142 *)
Definition CL_Expr_eval_def:
  CL_Expr_eval L model phi rho (CL_Expr_bvar i) = rho i /\
  CL_Expr_eval L model phi _ (CL_Expr_fvar _ _) = CL_SetTheory_empty L /\
  CL_Expr_eval L model phi _ (CL_Expr_sort u) = CL_SetTheory_univ L (CL_Level_eval phi u) /\
  CL_Expr_eval L model phi _ (CL_Expr_const n us) = model n (MAP (CL_Level_eval phi) us) /\
  CL_Expr_eval L model phi rho (CL_Expr_app f a) =
    CL_SetTheory_app L (CL_Expr_eval L model phi rho f) (CL_Expr_eval L model phi rho a) /\
  CL_Expr_eval L model phi rho (CL_Expr_lam ty body) =
    CL_SetModel_lamV L (CL_Expr_eval L model phi rho ty) (\x. CL_Expr_eval L model phi (CL_push x rho) body) /\
  CL_Expr_eval L model phi rho (CL_Expr_forallE ty body) =
    CL_SetModel_piV L (CL_Expr_eval L model phi rho ty) (\x. CL_Expr_eval L model phi (CL_push x rho) body) /\
  CL_Expr_eval L model phi rho (CL_Expr_letE _ v body) =
    CL_Expr_eval L model phi (CL_push (CL_Expr_eval L model phi rho v) rho) body /\
  CL_Expr_eval L model phi _ (CL_Expr_lit (CL_Literal_natVal n)) = CL_natLitVal L model n /\
  CL_Expr_eval L model phi _ (CL_Expr_lit (CL_Literal_strVal s)) = CL_strLitVal L model s /\
  CL_Expr_eval L model phi rho (CL_Expr_proj _ i e) = CL_field L (i + 1) (CL_Expr_eval L model phi rho e)
End

(* Lean: ConLeche.Level.assign  ConLeche/IsModel.lean:104-108 *)
Definition CL_Level_assign_def:
  (CL_Level_assign : CL_Name list -> num list -> CL_Name -> num) (p :: ps) (v :: vs) n =
    (if p = n then v else CL_Level_assign ps vs n) /\
  (CL_Level_assign : CL_Name list -> num list -> CL_Name -> num) _ _ _ = 0
End

(* Lean: ConLeche.ρ₀  ConLeche/IsModel.lean:144-145 *)
Definition CL_rho0_def:
  (CL_rho0 : 'V CL_SetTheory_ops -> num -> 'V) L x = CL_SetTheory_empty L
End

(* Lean: ConLeche.RuleHolds  ConLeche/IsModel.lean:176-191 *)
Definition CL_RuleHolds_def:
  CL_RuleHolds L model phi (cv:CL_ConstantVal) mI rP i (rl:CL_RecRule) <=>
    !e. CL_iotaEqOf cv mI rP i rl = SOME e ==> (?x. L.Mem x (CL_Expr_eval L model phi (CL_rho0 L) e))
End

(* Lean: ConLeche.ModelOf  ConLeche/IsModel.lean:193-208 *)
Definition CL_ModelOf_def:
  CL_ModelOf L model c <=>
    !vals.
      LENGTH vals = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams ==>
      (let phi = CL_Level_assign (CL_ConstantInfo_toConstantVal c).levelParams vals in
       L.Mem (model (CL_ConstantInfo_name c) vals)
         (CL_Expr_eval L model phi (CL_rho0 L) (CL_ConstantInfo_toConstantVal c).type) /\
       (case c of
          CL_ConstantInfo_defnInfo _ value _ =>
              model (CL_ConstantInfo_name c) vals = CL_Expr_eval L model phi (CL_rho0 L) value
        | CL_ConstantInfo_recInfo cv mI rP _ rules =>
              (!i (rl:CL_RecRule). oEL i rules = SOME rl ==> CL_RuleHolds L model phi cv mI rP i rl)
        | _ => T))
End

(* Lean: ConLeche.IsModel  ConLeche/IsModel.lean:210-214 *)
Definition CL_IsModel_def:
  CL_IsModel L model CC <=> !c. CC c ==> CL_ModelOf L model c
End

(* Lean: ConLeche.Declaration.constants  ConLeche/IsModel.lean:147-169 *)
Definition CL_Declaration_constants_def:
  CL_Declaration_constants (CL_Declaration_axiomDecl cv) =
    (if cv.name = CL_quotSoundName then
       [CL_quotAt CL_QuotKind_sound cv]
     else if cv.name = CL_sorryAxName then
       []
     else
       [CL_ConstantInfo_axiomInfo cv]) /\
  CL_Declaration_constants (CL_Declaration_defnDecl cv v hint) =
    (if CL_usesSorry v then [CL_ConstantInfo_axiomInfo cv] else [CL_ConstantInfo_defnInfo cv v hint]) /\
  CL_Declaration_constants (CL_Declaration_thmDecl cv _) = [CL_ConstantInfo_thmInfo cv] /\
  CL_Declaration_constants (CL_Declaration_opaqueDecl cv _) = [CL_ConstantInfo_axiomInfo cv] /\
  CL_Declaration_constants (CL_Declaration_quotDecl k cv) = [CL_quotAt k cv] /\
  CL_Declaration_constants (CL_Declaration_indDecl block _) = block
End

(* Lean: ConLeche.constantsOf  ConLeche/IsModel.lean:173-174 *)
Definition CL_constantsOf_def:
  CL_constantsOf ds = FLAT (MAP CL_Declaration_constants ds)
End
