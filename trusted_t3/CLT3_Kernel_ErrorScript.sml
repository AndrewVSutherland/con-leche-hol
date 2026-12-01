Theory CLT3_Kernel_Error
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.CheckError  ConLeche/Kernel/Error.lean:15-34 *)
Datatype:
  CL_CheckError =
    CL_CheckError_notImplemented CL_String
  | CL_CheckError_invalid CL_String
  | CL_CheckError_internal CL_String
End
