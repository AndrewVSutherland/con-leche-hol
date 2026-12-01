Theory CL3_Verify_Driver_Copies_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Kernel_Name CL_Kernel_Name_1 CL3_Verify_EnvBound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Driver.find?_of_nodup  Verify_Driver_Copies.lean:60 *)
Theorem CL_Driver_findQ_of_nodup:
  !(E:CL_Env).
    CL_NodupNames E ==>
    (!(ci:CL_ConstantInfo). MEM ci E.consts ==> CL_Env_findQ E (CL_ConstantInfo_name ci) = SOME ci)
Proof
  simp [CL_NodupNames_def, CL_Env_findQ_def] >>
  qsuff_tac
    `!l. ALL_DISTINCT (MAP CL_ConstantInfo_name l) ==>
         !ci. MEM ci l ==> FIND (\x. CL_ConstantInfo_name x = CL_ConstantInfo_name ci) l = SOME ci`
  >- metis_tac [] >>
  Induct >> simp [FIND_thm] >> rpt strip_tac >> gvs [] >>
  `CL_ConstantInfo_name h <> CL_ConstantInfo_name ci` by
    metis_tac [MEM_MAP_f] >>
  simp []
QED
