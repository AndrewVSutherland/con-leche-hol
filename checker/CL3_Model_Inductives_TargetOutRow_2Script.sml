Theory CL3_Model_Inductives_TargetOutRow_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_Lemmas CLT_Verify_Shift
  CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2 CL3_Model_Inductives_ContInst_3
  CL3_Model_Inductives_ContInst_4 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Model_Inductives_TargetOutRow_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtOutEs  Model_Inductives_TargetOutRow.lean:80 *)
Definition CL_Model_tgtOutEs_def:
  (CL_Model_tgtOutEs : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_LfpDatum -> num -> CL_Name list -> CL_TargetMajor -> num -> (CL_Name -> num) -> num -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (D:'V CL_Model_LfpDatum)
    (mm:num)
    (lps:CL_Name list)
    (M:CL_TargetMajor)
    (rP:num)
    (psi:CL_Name -> num)
    (i:num) =
    MAP
      (\(e:CL_Term_Term).
         CL_Term_Term_substAV (CL_Model_instTau L env mp psi D M.lvls rP M.ds) e
           (SND (CL_List_getD M.ctors i (CL_instInhabitedConstantVal, 0))))
      (D.resIdx (CL_Level_substFn psi lps M.lvls) mm i)
End
