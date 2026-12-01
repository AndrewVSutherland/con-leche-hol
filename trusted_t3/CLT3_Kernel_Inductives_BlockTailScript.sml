Theory CLT3_Kernel_Inductives_BlockTail
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.BlockPass  ConLeche/Kernel/Inductives/BlockTail.lean:24-42 *)
Datatype:
  CL_BlockPass = <|
    env1 : 'E ;
    p : CL_BlockShape ;
    kinds : CL_NestFieldKind list list list ;
    params : CL_Expr list ;
    rd : CL_ClassRead ;
    cls : CL_TargetMajor list ;
    tbl : CL_NestCtorNf list
  |>
End

(* Lean: ConLeche.declinedAtDefinition  ConLeche/Kernel/Inductives/BlockTail.lean:116-122 *)
Definition CL_declinedAtDefinition_def:
  CL_declinedAtDefinition =
    [CL_stringOfListName; CL_listNilName; CL_listConsName; CL_charOfNatName; CL_boolName]
End
