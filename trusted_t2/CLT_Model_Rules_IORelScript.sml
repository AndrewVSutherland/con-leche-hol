Theory CLT_Model_Rules_IORel
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.IOMem  ConLeche/Model/Rules/IORel.lean:47-52 *)
Definition CL_Model_Rules_IOMem_def:
  CL_Model_Rules_IOMem L env m phi d TT rho v <=>
    ?ta.
      CL_Verify_denote m env phi d TT = SOME ta /\
      CL_Model_WellDenotedTy L rho ta /\
      L.Mem v (CL_Semantics_interp L rho ta)
End

(* Lean: ConLeche.Model.Rules.IOHered  ConLeche/Model/Rules/IORel.lean:54-74 *)
Definition CL_Model_Rules_IOHered_def:
  (CL_Model_Rules_IOHered L env m phi d (CL_Expr_forallE ty body) rho v <=>
     (?tya.
        CL_Verify_denote m env phi d ty = SOME tya /\
        CL_Model_WellDenotedTy L rho tya /\
        (?FF. v = CL_SetTheory_graph L FF (CL_Semantics_interp L rho tya)) /\
        (?x. L.Mem x (CL_Semantics_interp L rho tya) /\ CL_SetTheory_app L v x <> CL_SetTheory_pt L) /\
        (!x.
           L.Mem x (CL_Semantics_interp L rho tya) ==>
           CL_SetTheory_app L v x = CL_SetTheory_pt L \/
           CL_Model_Rules_IOMem L env m phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
             (CL_Semantics_cons x rho)
             (CL_SetTheory_app L v x) \/
           CL_Model_Rules_IOHered L env m phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
             (CL_Semantics_cons x rho)
             (CL_SetTheory_app L v x)))) /\
  (CL_Model_Rules_IOHered L env m phi _ _ _ _ <=> F)
Termination
  WF_REL_TAC ‘measure (\(L, env, m, phi, d, e, rho, v). CL_Expr_sizeB e)’ >>
  rw [CL_Expr_sizeB_def, CLT_sizeB_instantiate1]
End

(* Lean: ConLeche.Model.Rules.IORel  ConLeche/Model/Rules/IORel.lean:76-79 *)
Definition CL_Model_Rules_IORel_def:
  CL_Model_Rules_IORel L env m phi d TT rho v <=>
    v = CL_SetTheory_pt L \/
    CL_Model_Rules_IOMem L env m phi d TT rho v \/
    CL_Model_Rules_IOHered L env m phi d TT rho v
End

(* Lean: ConLeche.Model.Rules.IORelN  ConLeche/Model/Rules/IORel.lean:81-85 *)
Definition CL_Model_Rules_IORelN_def:
  CL_Model_Rules_IORelN L env m phi d e TT rho v <=>
    CL_Model_Rules_IORel L env m phi d TT rho v /\
    (CL_Expr_ioNeutral e ==> v = CL_SetTheory_pt L \/ CL_Model_Rules_IOMem L env m phi d TT rho v)
End
