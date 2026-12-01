Theory CLT3_Kernel_Env
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.CheckMode  ConLeche/Kernel/Env.lean:20-58 *)
Datatype:
  CL_CheckMode =
    CL_CheckMode_verified
  | CL_CheckMode_trusted
End

(* Lean: ConLeche.CheckMode.verifiedChecks  ConLeche/Kernel/Env.lean:60-81 *)
Definition CL_CheckMode_verifiedChecks_def:
  (CL_CheckMode_verifiedChecks CL_CheckMode_verified <=> T) /\
  (CL_CheckMode_verifiedChecks CL_CheckMode_trusted <=> F)
End

(* Lean: ConLeche.ReducibilityHint.lt  ConLeche/Kernel/Env.lean:157-165 *)
Definition CL_ReducibilityHint_lt_def:
  (CL_ReducibilityHint_lt _ CL_ReducibilityHint_opaque <=> F) /\
  (CL_ReducibilityHint_lt CL_ReducibilityHint_abbrev _ <=> F) /\
  (CL_ReducibilityHint_lt CL_ReducibilityHint_opaque _ <=> T) /\
  (CL_ReducibilityHint_lt _ CL_ReducibilityHint_abbrev <=> T) /\
  (CL_ReducibilityHint_lt (CL_ReducibilityHint_regular h1) (CL_ReducibilityHint_regular h2) <=> h1 < h2)
End

(* Lean: ConLeche.ReducibilityHint.sameRegular  ConLeche/Kernel/Env.lean:167-177 *)
Definition CL_ReducibilityHint_sameRegular_def:
  (CL_ReducibilityHint_sameRegular (CL_ReducibilityHint_regular h1) (CL_ReducibilityHint_regular h2) <=>
     h1 = h2) /\
  (CL_ReducibilityHint_sameRegular _ _ <=> F)
End

(* Lean: ConLeche.instInhabitedConstantVal  ConLeche/Kernel/Env.lean:88-88 *)
Definition CL_instInhabitedConstantVal_def:
  CL_instInhabitedConstantVal =
    (<| name := CL_instInhabitedName ; levelParams := [] ; type := CL_instInhabitedExpr |> : CL_ConstantVal)
End

(* Lean: ConLeche.Expr.piSortTeleLen?  ConLeche/Kernel/Env.lean:376-390 *)
Definition CL_Expr_piSortTeleLenQ_def:
  CL_Expr_piSortTeleLenQ (CL_Expr_forallE _ body) = OPTION_MAP (\x. x + 1) (CL_Expr_piSortTeleLenQ body) /\
  CL_Expr_piSortTeleLenQ (CL_Expr_sort _) = SOME 0 /\
  CL_Expr_piSortTeleLenQ _ = NONE
End

(* Lean: ConLeche.indParamsOk  ConLeche/Kernel/Env.lean:392-425 *)
Definition CL_indParamsOk_def:
  CL_indParamsOk nP block <=>
    EVERY
      (\ci.
         case ci of
           CL_ConstantInfo_indInfo cvT _ =>
               (case CL_Expr_piSortTeleLenQ cvT.type of SOME n => nP <= n | NONE => T)
         | CL_ConstantInfo_ctorInfo _ nPc _ _ => nPc = nP
         | _ => T)
      block
End

(* Lean: ConLeche.QuotKind  ConLeche/Kernel/Env.lean:316-327 *)
Datatype:
  CL_QuotKind =
    CL_QuotKind_type
  | CL_QuotKind_ctor
  | CL_QuotKind_lift
  | CL_QuotKind_ind
  | CL_QuotKind_sound
End

(* Lean: ConLeche.BasisKind  ConLeche/Kernel/Env.lean:181-184 *)
Datatype:
  CL_BasisKind =
    CL_BasisKind_eqK
  | CL_BasisKind_natK
  | CL_BasisKind_emptyK
  | CL_BasisKind_falseK
  | CL_BasisKind_quotK
End

(* Lean: ConLeche.QuotKind.slot  ConLeche/Kernel/Env.lean:329-332 *)
Definition CL_QuotKind_slot_def:
  CL_QuotKind_slot CL_QuotKind_type = 0 /\
  CL_QuotKind_slot CL_QuotKind_ctor = 1 /\
  CL_QuotKind_slot CL_QuotKind_lift = 2 /\
  CL_QuotKind_slot CL_QuotKind_ind = 3 /\
  CL_QuotKind_slot CL_QuotKind_sound = 4
End

(* Lean: ConLeche.Declaration  ConLeche/Kernel/Env.lean:334-370 *)
Datatype:
  CL_Declaration =
    CL_Declaration_axiomDecl CL_ConstantVal
  | CL_Declaration_defnDecl CL_ConstantVal CL_Expr CL_ReducibilityHint
  | CL_Declaration_thmDecl CL_ConstantVal CL_Expr
  | CL_Declaration_opaqueDecl CL_ConstantVal CL_Expr
  | CL_Declaration_indDecl (CL_ConstantInfo list) num
  | CL_Declaration_quotDecl CL_QuotKind CL_ConstantVal
End

(* Lean: ConLeche.ConstantInfo.isStmtKind  ConLeche/Kernel/Env.lean:435-438 *)
Definition CL_ConstantInfo_isStmtKind_def:
  (CL_ConstantInfo_isStmtKind (CL_ConstantInfo_defnInfo _ _ _) <=> T) /\
  (CL_ConstantInfo_isStmtKind (CL_ConstantInfo_thmInfo _) <=> T) /\
  (CL_ConstantInfo_isStmtKind (CL_ConstantInfo_axiomInfo _) <=> T) /\
  (CL_ConstantInfo_isStmtKind _ <=> F)
End

(* Lean: ConLeche.Env.empty  ConLeche/Kernel/Env.lean:471-472 *)
Definition CL_Env_empty_def:
  CL_Env_empty = <| consts := [] ; tables := [] |>
End
