Theory CL3_Model_Inductives_GenRecExtra_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Model_Env_Laws CL_Model_Rules_RedSoundKit_3 CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CL3_Model_Inductives_GenRecExtra_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleFit_unpeel  Model_Inductives_GenRecExtra.lean:342 *)
Theorem CL_Model_teleFit_unpeel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ws:CL_Term_Term list) (TT:CL_Term_Term) (CC:CL_Term_Term) (sigma:num -> 'V) (fs:'V list) (X:'V).
       CL_Model_TeleFitPA L sigma TT ws CC ==>
       CL_Model_Rules_PiChain (LENGTH ws + LENGTH fs) TT ==>
       CL_Model_TeleFit L sigma CC fs X ==>
       CL_Model_TeleFit L sigma TT (MAP (CL_Semantics_interp L sigma) ws ++ fs) X)
Proof
  gen_tac >> strip_tac >> Induct
  >- (rpt gen_tac >> simp [Once CL_Model_TeleFitPA_cases])
  >> rpt gen_tac >> simp [Once CL_Model_TeleFitPA_cases] >> rpt strip_tac >>
  gvs [CL_Model_Rules_PiChain_def, ADD_CLAUSES] >>
  irule CL_Model_TeleFit_cons >> simp [] >>
  irule CL_Model_Rules_teleFit_of_inst0 >> simp [] >>
  first_x_assum irule >> simp [CL_Model_Rules_PiChain_inst] >>
  metis_tac []
QED
