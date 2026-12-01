Theory CL3_Model_Inductives_GenClsRows_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_piDom_at  Model_Inductives_GenClsRows.lean:49 *)
Theorem CL_Model_wellDenoted_piDom_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV tl B) ==>
       (!(l:num).
          l < LENGTH tl ==>
          (!(zs:'V list).
             CL_Semantics_SpineFit L rho (TAKE l tl) zs ==>
             CL_Model_WellDenotedTy L (CL_Semantics_consList zs rho)
               (CL_List_getD tl l CL_Term_instInhabitedTerm))))
Proof
  gen_tac >> strip_tac >> gen_tac >>
  Induct_on ‘tl’ >- simp[] >>
  rpt strip_tac >>
  gvs[CL_Semantics_mkPisAV_def] >>
  drule_then (fn th => gvs[th]) CL_Semantics_WellDenoted_pi >>
  Cases_on ‘l’ >| [
    Cases_on ‘zs’ >>
    gvs[CL_Semantics_SpineFit_def, CL_Semantics_consList_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_def, CL_Model_WellDenotedTy_def],
    Cases_on ‘zs’ >>
    gvs[CL_Semantics_SpineFit_def, CL_Semantics_consList_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_def] >>
    first_x_assum (qspec_then ‘CL_Semantics_cons h' rho’ mp_tac) >>
    simp[] >>
    disch_then (qspec_then ‘n’ mp_tac) >> simp[] >>
    disch_then drule >>
    simp[CL_List_getD_def, CL_Option_getD_def]
  ]
QED
