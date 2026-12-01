Theory Frag_Spec_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Syntax_1 Frag_Syntax_2

(* Lean: Fragment.instDecidableEqField  Spec.lean:50 *)
Definition instDecidableEqField_def:
  instDecidableEqField (x : Field) (x_1 : Field) <=> x = x_1
End

(* Lean: Fragment.instDecidableEqField.decEq  Spec.lean:50 *)
Definition instDecidableEqField_decEq_def:
  instDecidableEqField_decEq (x : Field) (x_1 : Field) <=>
    instDecidableEqField x x_1
End

(* Lean: Fragment.Field.isCont  Spec.lean:61 *)
Definition Field_isCont_def:
  Field_isCont Field_container = T /\
  Field_isCont _ = F
End
