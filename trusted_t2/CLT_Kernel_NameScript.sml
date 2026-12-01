Theory CLT_Kernel_Name
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Name  ConLeche/Kernel/Name.lean:19-39 *)
Datatype:
  CL_Name =
    CL_Name_anonymous
  | CL_Name_str CL_Name CL_String
  | CL_Name_num CL_Name num
End

(* Lean: ConLeche.Name.hashData  ConLeche/Kernel/Name.lean:19-39 *)
Definition CL_Name_hashData_def:
  CL_Name_hashData CL_Name_anonymous = 1723w /\
  CL_Name_hashData (CL_Name_str p s) = CL_mixHash (CL_mixHash 1w (CL_Name_hashData p)) (CL_String_hash s) /\
  CL_Name_hashData (CL_Name_num p n) = CL_mixHash (CL_mixHash 2w (CL_Name_hashData p)) (n2w n : word64)
End

(* Lean: ConLeche.Name.beq  ConLeche/Kernel/Name.lean:114-115 *)
Definition CL_Name_beq_def:
  CL_Name_beq (a:CL_Name) (b:CL_Name) <=> a = b
End
