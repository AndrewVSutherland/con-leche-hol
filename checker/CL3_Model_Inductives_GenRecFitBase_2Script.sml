Theory CL3_Model_Inductives_GenRecFitBase_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_TargetRuleData_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenLv  Model_Inductives_GenRecFitBase.lean:55 *)
Definition CL_Model_GenLv_def:
  (CL_Model_GenLv : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> (CL_Name -> num) -> num -> CL_ConstantVal # num -> bool)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (psij:CL_Name -> num)
    (j:num)
    (ctor:CL_ConstantVal # num) <=>
    !(q:CL_Name).
      MEM q (FST ctor).levelParams ==>
      psij q =
        (if IS_SOME (CL_Model_tgtMajor out j).member then
           psi q
         else
           CL_Level_substFn psi (FST ctor).levelParams (CL_Model_tgtMajor out j).lvls q)
End
