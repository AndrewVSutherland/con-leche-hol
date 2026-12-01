Theory CLT3_Kernel_Inductives_ClassRead
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Name CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ClassKey  ConLeche/Kernel/Inductives/ClassRead.lean:37-43 *)
Datatype:
  CL_ClassKey = <|
    ind : CL_Name ;
    lvls : CL_Level list ;
    ds : CL_Expr list
  |>
End

(* Lean: ConLeche.ClassSlot  ConLeche/Kernel/Inductives/ClassRead.lean:45-53 *)
Datatype:
  CL_ClassSlot =
    CL_ClassSlot_motive CL_ClassKey
  | CL_ClassSlot_minor num CL_Name ((num # num) list)
End

(* Lean: ConLeche.ClassRead  ConLeche/Kernel/Inductives/ClassRead.lean:55-61 *)
Datatype:
  CL_ClassRead = <|
    slots : CL_ClassSlot list ;
    recCls : num list
  |>
End

(* Lean: ConLeche.classOfMotiveVar  ConLeche/Kernel/Inductives/ClassRead.lean:77-80 *)
Definition CL_classOfMotiveVar_def:
  CL_classOfMotiveVar nP motPos p = if nP <= p then CL_List_findIdxQ (\x. x = p - nP) motPos else NONE
End

(* Lean: ConLeche.ClassRead.classes  ConLeche/Kernel/Inductives/ClassRead.lean:65-67 *)
Definition CL_ClassRead_classes_def:
  CL_ClassRead_classes (r:CL_ClassRead) =
    CL_List_filterMap (\x. case x of CL_ClassSlot_motive k => SOME k | _ => NONE) r.slots
End

(* Lean: ConLeche.ClassRead.motiveSlot  ConLeche/Kernel/Inductives/ClassRead.lean:69-73 *)
Definition CL_ClassRead_motiveSlot_def:
  CL_ClassRead_motiveSlot (r:CL_ClassRead) c =
    let ms = FILTER (\s. case oEL s r.slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
            (COUNT_LIST (LENGTH r.slots)) in
    oEL c ms
End

(* Lean: ConLeche.instInhabitedClassKey  ConLeche/Kernel/Inductives/ClassRead.lean:43-43 *)
Definition CL_instInhabitedClassKey_def:
  CL_instInhabitedClassKey = (<| ind := CL_instInhabitedName ; lvls := [] ; ds := [] |> : CL_ClassKey)
End

(* Lean: ConLeche.instInhabitedClassSlot  ConLeche/Kernel/Inductives/ClassRead.lean:53-53 *)
Definition CL_instInhabitedClassSlot_def:
  CL_instInhabitedClassSlot = CL_ClassSlot_motive CL_instInhabitedClassKey
End
