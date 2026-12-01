Theory CLT_Kernel_Env
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ReducibilityHint  ConLeche/Kernel/Env.lean:143-153 *)
Datatype:
  CL_ReducibilityHint =
    CL_ReducibilityHint_opaque
  | CL_ReducibilityHint_abbrev
  | CL_ReducibilityHint_regular num
End

(* Lean: ConLeche.IndCaps  ConLeche/Kernel/Env.lean:186-229 *)
Datatype:
  CL_IndCaps = <|
    eta : bool ;
    all : CL_Name list ;
    nparams : num ;
    nIdx : num ;
    ctors : CL_Name list ;
    neverZero : bool
  |>
End

(* Lean: ConLeche.ConstantVal  ConLeche/Kernel/Env.lean:83-88 *)
Datatype:
  CL_ConstantVal = <|
    name : CL_Name ;
    levelParams : CL_Name list ;
    type : CL_Expr
  |>
End

(* Lean: ConLeche.RecRuleFire  ConLeche/Kernel/Env.lean:90-122 *)
Datatype:
  CL_RecRuleFire =
    CL_RecRuleFire_plain
  | CL_RecRuleFire_nested (CL_Level list) (CL_Expr list)
  | CL_RecRuleFire_levels (CL_Level list)
End

(* Lean: ConLeche.RecRule  ConLeche/Kernel/Env.lean:124-141 *)
Datatype:
  CL_RecRule = <|
    ctor : CL_Name ;
    nfields : num ;
    fire : CL_RecRuleFire ;
    rhs : CL_Expr
  |>
End

(* Lean: ConLeche.ProjTable  ConLeche/Kernel/Env.lean:231-267 *)
Datatype:
  CL_ProjTable = <|
    structName : CL_Name ;
    levelParams : CL_Name list ;
    numParams : num ;
    ctor : CL_Name ;
    numFields : num ;
    bodies : CL_Expr list
  |>
End

(* Lean: ConLeche.ProjEntry  ConLeche/Kernel/Env.lean:269-282 *)
Datatype:
  CL_ProjEntry = <|
    structName : CL_Name ;
    idx : num ;
    levelParams : CL_Name list ;
    numParams : num ;
    ctor : CL_Name ;
    numFields : num ;
    body : CL_Expr
  |>
End

(* Lean: ConLeche.ConstantInfo  ConLeche/Kernel/Env.lean:290-314 *)
Datatype:
  CL_ConstantInfo =
    CL_ConstantInfo_axiomInfo CL_ConstantVal
  | CL_ConstantInfo_defnInfo CL_ConstantVal CL_Expr CL_ReducibilityHint
  | CL_ConstantInfo_thmInfo CL_ConstantVal
  | CL_ConstantInfo_indInfo CL_ConstantVal CL_IndCaps
  | CL_ConstantInfo_ctorInfo CL_ConstantVal num num CL_Name
  | CL_ConstantInfo_recInfo CL_ConstantVal num num bool (CL_RecRule list)
End

(* Lean: ConLeche.ConstantInfo.toConstantVal  ConLeche/Kernel/Env.lean:429-431 *)
Definition CL_ConstantInfo_toConstantVal_def:
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_axiomInfo v) = v /\
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_defnInfo v _ _) = v /\
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_thmInfo v) = v /\
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_indInfo v _) = v /\
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_ctorInfo v _ _ _) = v /\
  CL_ConstantInfo_toConstantVal (CL_ConstantInfo_recInfo v _ _ _ _) = v
End

(* Lean: ConLeche.ConstantInfo.name  ConLeche/Kernel/Env.lean:433-433 *)
Definition CL_ConstantInfo_name_def:
  CL_ConstantInfo_name c = (CL_ConstantInfo_toConstantVal c).name
End

(* Lean: ConLeche.Env  ConLeche/Kernel/Env.lean:455-467 *)
Datatype:
  CL_Env = <|
    consts : CL_ConstantInfo list ;
    tables : CL_ProjTable list
  |>
End

(* Lean: ConLeche.ProjTable.entry  ConLeche/Kernel/Env.lean:284-288 *)
Definition CL_ProjTable_entry_def:
  CL_ProjTable_entry (tbl:CL_ProjTable) i =
    <| structName := tbl.structName ;
       idx := i ;
       levelParams := tbl.levelParams ;
       numParams := tbl.numParams ;
       ctor := tbl.ctor ;
       numFields := tbl.numFields ;
       body := CL_List_getD tbl.bodies i CL_instInhabitedExpr |>
End

(* Lean: ConLeche.Env.find?  ConLeche/Kernel/Env.lean:474-475 *)
Definition CL_Env_findQ_def:
  CL_Env_findQ env n = FIND (\x. CL_ConstantInfo_name x = n) env.consts
End

(* Lean: ConLeche.Env.findTable?  ConLeche/Kernel/Env.lean:477-482 *)
Definition CL_Env_findTableQ_def:
  CL_Env_findTableQ env TT =
    if IS_SOME (CL_Env_findQ env TT) then FIND (\(x:CL_ProjTable). x.structName = TT) env.tables else NONE
End

(* Lean: ConLeche.Env.findProj?  ConLeche/Kernel/Env.lean:484-490 *)
Definition CL_Env_findProjQ_def:
  CL_Env_findProjQ env TT i =
    case CL_Env_findTableQ env TT of
      SOME (tbl:CL_ProjTable) => (if i < tbl.numFields then SOME (CL_ProjTable_entry tbl i) else NONE)
    | NONE => NONE
End
