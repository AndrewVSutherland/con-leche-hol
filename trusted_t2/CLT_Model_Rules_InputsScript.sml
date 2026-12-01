Theory CLT_Model_Rules_Inputs
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.NatSuccRow  ConLeche/Model/Rules/Inputs.lean:52-63 *)
Definition CL_Model_Rules_NatSuccRow_def:
  CL_Model_Rules_NatSuccRow L env m phi <=>
    !d w n ea.
      CL_natLitSupported env ==>
      CL_rawNatLitQ w = SOME n ==>
      CL_Verify_denote m env phi d (CL_Expr_app (CL_Expr_const CL_natSuccName []) w) = SOME ea ==>
      (?ra.
         CL_Verify_denote m env phi d (CL_Expr_lit (CL_Literal_natVal (n + 1))) = SOME ra /\
         (!rho.
            CL_Semantics_WellDenoted L rho ea ==>
            CL_Semantics_WellDenoted L rho ra /\ CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ra))
End

(* Lean: ConLeche.Model.Rules.NatOpRow  ConLeche/Model/Rules/Inputs.lean:65-77 *)
Definition CL_Model_Rules_NatOpRow_def:
  CL_Model_Rules_NatOpRow L env m phi <=>
    !d c wa wb r n1 n2 ea.
      MEM c CL_Rules_natBinOpNames ==>
      IS_SOME (CL_Env_findQ env c) ==>
      CL_rawNatLitQ wa = SOME n1 ==>
      CL_rawNatLitQ wb = SOME n2 ==>
      CL_natOpResult c n1 n2 = SOME r ==>
      CL_Verify_denote m env phi d (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) wa) wb) = SOME ea ==>
      (?ra.
         CL_Verify_denote m env phi d r = SOME ra /\
         (!rho.
            CL_Semantics_WellDenoted L rho ea ==>
            CL_Semantics_WellDenoted L rho ra /\ CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ra))
End

(* Lean: ConLeche.Model.Rules.NatOpHead  ConLeche/Model/Rules/Inputs.lean:79-94 *)
Definition CL_Model_Rules_NatOpHead_def:
  CL_Model_Rules_NatOpHead L env m phi <=>
    !c.
      MEM c CL_Rules_natBinOpNames ==>
      IS_SOME (CL_Env_findQ env c) ==>
      CL_natLitSupported env /\
      (!d ca.
         CL_Verify_denote m env phi d (CL_Expr_const c []) = SOME ca ==>
         (!rho.
            ?b1 b2 X.
              L.Mem (CL_Semantics_interp L rho ca)
                (CL_SetModel_piR L b1 (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))
                   (\x.
                      CL_SetModel_piR L b2
                        (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))
                        (\x1. X)))))
End

(* Lean: ConLeche.Model.Rules.RulesInputs  ConLeche/Model/Rules/Inputs.lean:96-115 *)
Definition CL_Model_Rules_RulesInputs_def:
  CL_Model_Rules_RulesInputs L env m phi <=>
    CL_Model_ConstType L env m phi /\
    CL_Model_NatHeads L env m phi /\
    CL_Model_AcvalDefnInst L env m /\
    CL_Model_TowerOk L env m phi /\
    CL_Model_RecRules L env m phi /\
    CL_Model_Rules_NatSuccRow L env m phi /\
    CL_Model_Rules_NatOpRow L env m phi /\
    CL_Model_Rules_NatOpHead L env m phi
End
