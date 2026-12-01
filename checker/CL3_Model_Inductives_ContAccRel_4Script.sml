Theory CL3_Model_Inductives_ContAccRel_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_Verify_Denote_Lemmas CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_ContAccRel_1 CL3_Model_Inductives_ContAccRel_2
  CL3_Model_Inductives_ContAccRel_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.parsLen_dsa  Model_Inductives_ContAccRel.lean:129 *)
Theorem CL_Model_parsLen_dsa:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list) (us:CL_Level list) (hi:num) (ds:CL_Expr list) (dsa:CL_Term_Term list).
             CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
             LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
             (!(mm:num). mm < D.k ==> LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH dsa))))
Proof
  rpt strip_tac >>
  drule CL_Model_DenoteSpine_length_eq >> strip_tac >>
  fs [CL_Model_EnvModelM_def] >>
  qpat_x_assum `!D. MEM D _ ==> _` (qspec_then `D` mp_tac) >>
  simp [CL_Model_LfpClause_def] >> strip_tac >>
  metis_tac []
QED
