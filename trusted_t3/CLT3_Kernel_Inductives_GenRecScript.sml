Theory CLT3_Kernel_Inductives_GenRec
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.classNPcOf  ConLeche/Kernel/Inductives/GenRec.lean:488-494 *)
Definition CL_classNPcOf_def:
  CL_classNPcOf (p:CL_BlockShape) (fe:CL_FEnv) II =
    if MEM II (CL_BlockShape_memberNames p) then
      p.nP
    else
      case CL_FEnv_findQ fe II of SOME (CL_ConstantInfo_indInfo _ caps) => caps.nparams | _ => 0
End

(* Lean: ConLeche.ClassField  ConLeche/Kernel/Inductives/GenRec.lean:63-69 *)
Datatype:
  CL_ClassField =
    CL_ClassField_ordinary
  | CL_ClassField_recursive num num
End

(* Lean: ConLeche.ClassCtor  ConLeche/Kernel/Inductives/GenRec.lean:71-84 *)
Datatype:
  CL_ClassCtor = <|
    cv : CL_ConstantVal ;
    nF : num ;
    kinds : CL_ClassField list ;
    tyD : CL_Expr ;
    tyN : CL_Expr
  |>
End

(* Lean: ConLeche.ClassGen  ConLeche/Kernel/Inductives/GenRec.lean:91-103 *)
Datatype:
  CL_ClassGen = <|
    nP : num ;
    params : CL_Expr list ;
    cls : CL_TargetMajor list ;
    formerTys : CL_Expr list ;
    slots : CL_ClassSlot list ;
    ctors : CL_ClassCtor list list ;
    elim : CL_Level ;
    pre : CL_Expr list
  |>
End

(* Lean: ConLeche.ClassGen.binder  ConLeche/Kernel/Inductives/GenRec.lean:109-110 *)
Definition CL_ClassGen_binder_def:
  CL_ClassGen_binder (xg:CL_ClassGen) x = CL_Expr_fvarTypeD x
End

(* Lean: ConLeche.ClassGen.slotVar  ConLeche/Kernel/Inductives/GenRec.lean:112-113 *)
Definition CL_ClassGen_slotVar_def:
  CL_ClassGen_slotVar (g:CL_ClassGen) s = CL_Expr_fvar (g.nP + s) (CL_Expr_sort CL_Level_zero)
End

(* Lean: ConLeche.ClassGen.motVar  ConLeche/Kernel/Inductives/GenRec.lean:115-117 *)
Definition CL_ClassGen_motVar_def:
  CL_ClassGen_motVar (g:CL_ClassGen) c =
    CL_ClassGen_slotVar g
      (CL_Option_getD (CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) c) 0)
End

(* Lean: ConLeche.classLeafAt  ConLeche/Kernel/Inductives/GenRec.lean:269-273 *)
Definition CL_classLeafAt_def:
  CL_classLeafAt (M:CL_TargetMajor) leaf <=>
    case CL_Expr_getAppFn leaf of CL_Expr_const II _ => II = M.ind | _ => F
End

(* Lean: ConLeche.classMinorSlot  ConLeche/Kernel/Inductives/GenRec.lean:219-228 *)
Definition CL_classMinorSlot_def:
  (CL_classMinorSlot : CL_ClassRead -> num -> CL_Name -> CL_Cached_CState -> (CL_CheckError, (num # (num # num) list) # CL_Cached_CState) CL_Except)
    (rd:CL_ClassRead)
    c
    CC =
    let hits = CL_List_filterMap
            (\s.
               case oEL s rd.slots of
                 SOME (CL_ClassSlot_minor c' C' ihs) => (if c' = c /\ C' = CC then SOME (s, ihs) else NONE)
               | _ => NONE)
            (COUNT_LIST (LENGTH rd.slots)) in
    case hits of
      [x] => CL_StateT_pure x
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (I
                  (CL_Str
                     "generated recursor: the recursors' prefix does not have exactly one minor premise for ") ++
                  CL_Name_render CC ++
                  I (CL_Str " (official: invalid recursor)")))
End

(* Lean: ConLeche.classBinder  ConLeche/Kernel/Inductives/GenRec.lean:105-107 *)
Definition CL_classBinder_def:
  CL_classBinder x = CL_Expr_fvarTypeD x
End

(* Lean: ConLeche.ClassSlot.isMinor  ConLeche/Kernel/Inductives/GenRec.lean:214-217 *)
Definition CL_ClassSlot_isMinor_def:
  (CL_ClassSlot_isMinor (CL_ClassSlot_minor _ _ _) <=> T) /\
  (CL_ClassSlot_isMinor (CL_ClassSlot_motive _) <=> F)
End

(* Lean: ConLeche.classRecOf  ConLeche/Kernel/Inductives/GenRec.lean:536-541 *)
Definition CL_classRecOf_def:
  CL_classRecOf recCls (cvGs:CL_ConstantVal list) t =
    OPTION_MAP (\r. (CL_List_getD cvGs r CL_instInhabitedConstantVal).name)
      (FIND (\r. CL_List_getD recCls r 0 = t) (COUNT_LIST (LENGTH cvGs)))
End
