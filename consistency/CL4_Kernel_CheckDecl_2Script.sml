Theory CL4_Kernel_CheckDecl_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CL3_Kernel_CheckDecl_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The pure fold of ConLeche/Kernel/CheckDecl.lean, at the monad `CheckM` (untrusted; the HOL port had the
   step `CL_checkDecl_CheckM` only).  Used by the statement of ConLeche.Semantics.checkDeclsPure_envWF. *)

(* Lean: ConLeche.checkDeclsPure  Kernel_CheckDecl.lean:184 *)
Definition CL_checkDeclsPure_CheckM_def:
  (CL_checkDeclsPure_CheckM : CL_CheckMode -> CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Declaration list -> (CL_CheckError, CL_Env) CL_Except)
    (mode:CL_CheckMode)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (ds:CL_Declaration list) =
    CL_List_foldlM_exc (CL_checkDecl_CheckM mode ops pins) CL_Env_empty ds
End
