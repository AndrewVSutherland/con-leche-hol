Theory CLT_Kernel_Inductives_IotaEq
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.motiveLevel?  ConLeche/Kernel/Inductives/IotaEq.lean:32-43 *)
Definition CL_motiveLevelQ_def:
  CL_motiveLevelQ pre nIdx body =
    case CL_Expr_getAppFn body of
      CL_Expr_bvar k =>
          (if nIdx + 1 <= k /\ k < nIdx + 1 + LENGTH pre then
             case CL_Expr_piResult (CL_List_getD pre (LENGTH pre - 1 - (k - (nIdx + 1))) CL_instInhabitedExpr) of
               CL_Expr_sort u => SOME u
             | _ => NONE
           else
             NONE)
    | _ => NONE
End
