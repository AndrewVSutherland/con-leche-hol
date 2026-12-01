Theory CL3_Model_Inductives_FormerInEnv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Model_Currency CLT_Verify_Denote CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_FormerInEnv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem former_find_mem[local]:
  !xs P x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.FormerInEnv.mem  Model_Inductives_FormerInEnv.lean:149 *)
Theorem CL_Model_FormerInEnv_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvTa:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Model_FormerInEnv L env (FST mp) cvTa caps ==>
          (!(psi:CL_Name -> num) (TT:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 cvTa.type = SOME TT ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (FST mp cvTa.name psi)) (CL_Semantics_interp L rho TT)))))
Proof
  rpt strip_tac >>
  fs [CL_Model_FormerInEnv_def, CL_Env_findQ_def] >>
  drule former_find_mem >> strip_tac >>
  fs [CL_Model_FormerDeclared_def] >>
  qpat_x_assum `!p. ?Ts Tr. _` (qspec_then `psi` strip_assume_tac) >>
  fs [] >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (mp_tac o
    el 3 o CONJUNCTS o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  disch_then (qspec_then `CL_ConstantInfo_indInfo cvS caps` mp_tac) >>
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac []
QED
