Theory CLT_Kernel_PropWhen
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PropWhen  ConLeche/Kernel/PropWhen.lean:32-38 *)
Datatype:
  CL_PropWhen =
    CL_PropWhen_never
  | CL_PropWhen_ifAllZero (CL_Name list)
End

(* Lean: ConLeche.PropWhen.holds  ConLeche/Kernel/PropWhen.lean:42-45 *)
Definition CL_PropWhen_holds_def:
  (CL_PropWhen_holds phi CL_PropWhen_never <=> F) /\
  (CL_PropWhen_holds phi (CL_PropWhen_ifAllZero ps) <=> EVERY (\n. phi n = 0) ps)
End

(* Lean: ConLeche.PropWhen.isNever  ConLeche/Kernel/PropWhen.lean:52-55 *)
Definition CL_PropWhen_isNever_def:
  (CL_PropWhen_isNever CL_PropWhen_never <=> T) /\
  (CL_PropWhen_isNever (CL_PropWhen_ifAllZero _) <=> F)
End

(* Lean: ConLeche.PropWhen.inter  ConLeche/Kernel/PropWhen.lean:70-76 *)
Definition CL_PropWhen_inter_def:
  CL_PropWhen_inter CL_PropWhen_never _ = CL_PropWhen_never /\
  CL_PropWhen_inter (CL_PropWhen_ifAllZero _) CL_PropWhen_never = CL_PropWhen_never /\
  CL_PropWhen_inter (CL_PropWhen_ifAllZero ps) (CL_PropWhen_ifAllZero qs) = CL_PropWhen_ifAllZero (ps ++ qs)
End

(* Lean: ConLeche.PropWhen.bindZ.go  ConLeche/Kernel/PropWhen.lean:96-99 *)
Definition CL_PropWhen_bindZ_go_def:
  CL_PropWhen_bindZ_go (f:CL_Name -> CL_PropWhen) [] = CL_PropWhen_ifAllZero [] /\
  CL_PropWhen_bindZ_go (f:CL_Name -> CL_PropWhen) (n :: rest) =
    CL_PropWhen_inter (f n) (CL_PropWhen_bindZ_go f rest)
End

(* Lean: ConLeche.PropWhen.bindZ  ConLeche/Kernel/PropWhen.lean:101-105 *)
Definition CL_PropWhen_bindZ_def:
  CL_PropWhen_bindZ f CL_PropWhen_never = CL_PropWhen_never /\
  CL_PropWhen_bindZ f (CL_PropWhen_ifAllZero ps) = CL_PropWhen_bindZ_go f ps
End
