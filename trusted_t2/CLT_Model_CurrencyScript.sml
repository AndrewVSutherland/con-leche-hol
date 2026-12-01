Theory CLT_Model_Currency
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Shift
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenotedTy  ConLeche/Model/Currency.lean:30-36 *)
Definition CL_Model_WellDenotedTy_def:
  CL_Model_WellDenotedTy L rho e <=>
    CL_Semantics_WellDenoted L rho e /\ CL_SetTheory_IsTy L (CL_Semantics_interp L rho e)
End

(* Lean: ConLeche.Model.LeavesGr  ConLeche/Model/Currency.lean:72-77 *)
Definition CL_Model_LeavesGr_def:
  CL_Model_LeavesGr L env m phi d e rho <=>
    !l.
      MEM l (CL_Expr_fvarLeaves e) ==>
      (!tya. CL_Verify_denote m env phi d (SND l) = SOME tya ==> CL_Model_WellDenotedTy L rho tya)
End

(* Lean: ConLeche.Model.CtxOk  ConLeche/Model/Currency.lean:38-52 *)
Definition CL_Model_CtxOk_def:
  CL_Model_CtxOk L env m phi d Deltaa e <=>
    LENGTH Deltaa = d /\
    (!l.
       MEM l (CL_Expr_fvarLeaves e) ==>
       FST l < d /\
       CL_Expr_fvarsBelow (FST l) (SND l) /\
       (?tya Aa.
          CL_Verify_denote m env phi d (SND l) = SOME tya /\
          oEL (d - 1 - FST l) Deltaa = SOME Aa /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Semantics_interp L rho tya = CL_Semantics_interp L (\j. rho (j + (d - 1 - FST l) + 1)) Aa) /\
          (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho tya)))
End

(* Lean: ConLeche.Model.CtxOkS  ConLeche/Model/Currency.lean:54-70 *)
Definition CL_Model_CtxOkS_def:
  CL_Model_CtxOkS L env m phi d Deltaa e <=>
    LENGTH Deltaa = d /\
    (!l.
       MEM l (CL_Expr_fvarLeaves e) ==>
       FST l < d /\
       CL_Expr_fvarsBelow (FST l) (SND l) /\
       (?tya Aa.
          CL_Verify_denote m env phi d (SND l) = SOME tya /\
          oEL (d - 1 - FST l) Deltaa = SOME Aa /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Semantics_interp L rho tya = CL_Semantics_interp L (\j. rho (j + (d - 1 - FST l) + 1)) Aa)))
End
