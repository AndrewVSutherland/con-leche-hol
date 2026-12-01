Theory CLT_Verify_Level
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.substFn  ConLeche/Verify/Level.lean:25-28 *)
Definition CL_Level_substFn_def:
  CL_Level_substFn phi (k :: ks) (v :: vs) n =
    (if k = n then CL_Level_eval phi v else CL_Level_substFn phi ks vs n) /\
  CL_Level_substFn phi _ _ n = phi n
End
