Theory CLT3_Kernel_NatOpPinSet
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.NatOpPinSet  ConLeche/Kernel/NatOpPinSet.lean:35-68 *)
Datatype:
  CL_NatOpPinSet = <|
    toolchain : CL_String ;
    divPin : CL_Expr ;
    modPin : CL_Expr ;
    gcdPin : CL_Expr ;
    landPin : CL_Expr ;
    lorPin : CL_Expr ;
    xorPin : CL_Expr ;
    shiftLeftPin : CL_Expr ;
    shiftRightPin : CL_Expr ;
    divProofs : CL_Expr list ;
    modProofs : CL_Expr list ;
    gcdProofs : CL_Expr list ;
    landProofs : CL_Expr list ;
    lorProofs : CL_Expr list ;
    xorProofs : CL_Expr list ;
    shiftLeftProofs : CL_Expr list ;
    shiftRightProofs : CL_Expr list ;
    divTypePins : (CL_Name # CL_Expr) list ;
    modTypePins : (CL_Name # CL_Expr) list ;
    gcdTypePins : (CL_Name # CL_Expr) list ;
    landTypePins : (CL_Name # CL_Expr) list ;
    lorTypePins : (CL_Name # CL_Expr) list ;
    xorTypePins : (CL_Name # CL_Expr) list ;
    shiftLeftTypePins : (CL_Name # CL_Expr) list ;
    shiftRightTypePins : (CL_Name # CL_Expr) list
  |>
End
