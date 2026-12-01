Theory CL3_Model_Inductives_ContN2_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Reading_SubstFvars_1 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.interp_substTele_key  Model_Inductives_ContN2.lean:494 *)
Theorem CL_Model_interp_substTele_key:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(dsa:CL_Term_Term list) (hi:num) (X:CL_Term_Term list) (u:num) (rho:num -> 'V).
       CL_Semantics_interp L rho
         (CL_Semantics_mkPisAV
            (CL_Term_Term_substTele
               (CL_Model_substTau (LENGTH dsa) hi (\(i:num). CL_List_getD dsa i CL_Term_instInhabitedTerm))
               0
               X)
            (CL_Term_Term_sort u)) =
         CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
           (CL_Semantics_mkPisAV X (CL_Term_Term_sort u)))
Proof
  rpt strip_tac
  >> qspecl_then
       [`CL_Model_substTau (LENGTH dsa) hi (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm)`,
        `CL_Term_Term_sort u`, `X`, `0`]
       (mp_tac o GSYM) CL_Term_Term_substAV_mkPisAV
  >> simp [CL_Term_Term_substAV_def]
  >> disch_then (fn th => simp [th, CL_Semantics_interp_substAV])
  >> drule_then
       (qspecl_then [`dsa`, `hi`, `LENGTH dsa`] mp_tac)
       CL_Model_keyFrame_eq_substE
  >> simp []
QED
