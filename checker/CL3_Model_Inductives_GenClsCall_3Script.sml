Theory CL3_Model_Inductives_GenClsCall_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_GenClsCall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_mem_getD  Model_Inductives_GenClsCall.lean:288 *)
Theorem CL_Model_spineFit_mem_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (rho:num -> 'V) (xs:'V list).
       CL_Semantics_SpineFit L rho Ds xs ==>
       (!(k:num).
          k < LENGTH Ds ==>
          L.Mem (CL_List_getD xs k (CL_SetTheory_pt L))
            (CL_Semantics_interp L (CL_Semantics_consList (TAKE k xs) rho)
               (CL_List_getD Ds k CL_Term_instInhabitedTerm))))
Proof
  gen_tac >> disch_tac
  >> Induct_on `Ds` >> simp []
  >> rpt gen_tac >> Cases_on `xs`
  >> simp [CL_Semantics_SpineFit_def]
  >> strip_tac >> Cases
  >> fs [CL_Semantics_consList_def, CL_List_getD_def,
         CL_Option_getD_def, oEL_def, TAKE_def]
  >> metis_tac []
QED
