Theory CL3_Model_Inductives_BlockRecPreRun_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CL_Semantics_Interp_1 CLT_Term_Subst
  CL_Semantics_Kit_1 CL_Verify_Denote_VClosed_1 CLT_Verify_Denote_VClosed CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Model_Inductives_BlockRecRule_1 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.map_fieldBvars  Model_Inductives_BlockRecPreRun.lean:393 *)
Theorem CL_Model_map_fieldBvars:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(xs:'V list) (fs:'V list) (rho:num -> 'V) (rP:num) (nF:num).
       LENGTH xs = rP ==>
       LENGTH fs = nF ==>
       MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
         (MAP (\(k:num). CL_Term_Term_bvar (rP + nF - 1 - (rP + k))) (COUNT_LIST nF)) =
         fs)
Proof
  rpt strip_tac
  >> rw [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
  >> qpat_x_assum `CL_SetTheory L` (fn th =>
       qspecl_then [`xs ++ fs`, `rho`, `LENGTH xs + x`] mp_tac
         (MATCH_MP CL_Model_interp_bvarAt th))
  >> simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Model.interp_liftN_insert  Model_Inductives_BlockRecPreRun.lean:424 *)
Theorem CL_Model_interp_liftN_insert:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:'V list) (ws:'V list) (rho:num -> 'V) (e:CL_Term_Term).
       CL_Semantics_interp L (CL_Semantics_consList ws (CL_Semantics_consList us rho))
         (CL_Term_Term_liftN (LENGTH us) e (LENGTH ws)) =
         CL_Semantics_interp L (CL_Semantics_consList ws rho) e)
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_SetTheory L` (fn th =>
       simp [MATCH_MP CL_Semantics_interp_liftN th,
             MATCH_MP CL_Model_shiftE_consList_ih th])
QED

(* Lean: ConLeche.Model.spineFit_liftDomsK_insert  Model_Inductives_BlockRecPreRun.lean:432 *)
Theorem CL_Model_spineFit_liftDomsK_insert:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:'V list) (rho:num -> 'V) (Ds:CL_Term_Term list) (ws:'V list) (vs:'V list).
       CL_Semantics_SpineFit L (CL_Semantics_consList ws (CL_Semantics_consList us rho))
         (CL_Model_liftDomsK (LENGTH us) (LENGTH ws) Ds)
         vs <=>
         CL_Semantics_SpineFit L (CL_Semantics_consList ws rho) Ds vs)
Proof
rpt gen_tac >> strip_tac >> ntac 2 gen_tac
  >> Induct_on `Ds` >> rpt gen_tac >> Cases_on `vs`
  >> simp [CL_Model_liftDomsK_def, CL_Semantics_SpineFit_def,
           CL_Model_interp_liftN_insert]
  >> rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons v _) _ vs`
  >> first_x_assum (qspecl_then [`ws ++ [v]`, `vs`] mp_tac)
  >> simp [CL_Semantics_consList_append, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Model.liftDomsK_eq_self_of_bounded  Model_Inductives_BlockRecPreRun.lean:477 *)
Theorem CL_Model_liftDomsK_eq_self_of_bounded:
  !(KK:num) (k:num) (Ds:CL_Term_Term list).
    (!(l:num).
       l < LENGTH Ds ==> CL_Term_Term_bvarsBelow (k + l) (CL_List_getD Ds l CL_Term_instInhabitedTerm)) ==>
    CL_Model_liftDomsK KK k Ds = Ds
Proof
  gen_tac >> Induct_on `Ds` >> simp [CL_Model_liftDomsK_def]
  >> rpt strip_tac
  >> ‘CL_Term_Term_bvarsBelow k h’ by
       (first_x_assum (qspec_then `0` mp_tac)
        >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_def])
  >> simp [CL_Term_Term_liftN_eq_self]
  >> first_x_assum irule
  >> rpt strip_tac
  >> first_x_assum (qspec_then `SUC l` mp_tac)
  >> simp [CL_List_getD_def, oEL_def]
  >> simp [ADD1, AC ADD_ASSOC ADD_COMM]
QED
