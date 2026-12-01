Theory CL3_Model_Inductives_GenRecExtra_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Term_Subst CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Model_WellDenotedTransport_1 CL3_Verify_Denote_TeleOpen_1 CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_GenRecExtra_4 CL3_Model_Inductives_GenRecExtra_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.instSeq_acval  Model_Inductives_GenRecExtra.lean:1564 *)
Theorem CL_Model_instSeq_acval:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(n:CL_Name) (psi:CL_Name -> num) (ws:CL_Term_Term list) (t:num).
          CL_Term_Term_instSeq ws t (m n psi) = m n psi))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct >>
  rw [CL_Term_Term_instSeq_def] >> drule_all CL_Model_acval_inst_self >> simp []
QED
