Theory CL3_Model_Inductives_GenRecFit1_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_SetTheory_Core CL_Model_Rules_RedSoundKit_4 CLT_Model_Env_Laws
  CLT_Verify_Denote_VClosed CLT_Semantics_Interp CL_Model_Rules_RedSoundKit_3 CLT_SetTheory_Derive_Pt
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_GenClsData_1 CL3_Model_Inductives_GenClsData_4
  CL3_Model_Inductives_GenRecFit2_1 CL3_Model_Inductives_GenRecFit1_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.sat_of_spineFit_rev  Model_Inductives_GenRecFit1.lean:242 *)
Theorem CL_Model_sat_of_spineFit_rev:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(doms:CL_Term_Term list) (sigma:num -> 'V) (ys:'V list).
       CL_Semantics_SpineFit L sigma doms ys ==>
       CL_Semantics_Sat L (REVERSE doms) (CL_Semantics_consList ys sigma))
Proof
  rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn st =>
    qspecl_then [`doms`, `ys`, `[]`, `sigma`] mp_tac
      (MATCH_MP CL_Model_sat_of_spineFit st)) >>
  simp [CL_Semantics_Sat_nil]
QED

(* Lean: ConLeche.Model.teleFitPA_move  Model_Inductives_GenRecFit1.lean:254 *)
Theorem CL_Model_teleFitPA_move:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (rho:num -> 'V) (TT:CL_Term_Term) (ass:CL_Term_Term list) (bs:CL_Term_Term list) (r:CL_Term_Term).
       CL_Term_Term_bvarsBelow 0 TT ==>
       CL_Model_Rules_PiChain (LENGTH ass) TT ==>
       CL_Model_TeleFitPA L sigma TT ass r ==>
       LENGTH bs = LENGTH ass ==>
       (!(q:num).
          q < LENGTH ass ==>
          CL_Semantics_interp L rho (CL_List_getD bs q CL_Term_instInhabitedTerm) =
            CL_Semantics_interp L sigma (CL_List_getD ass q CL_Term_instInhabitedTerm)) ==>
       (?(r':CL_Term_Term). CL_Model_TeleFitPA L rho TT bs r'))
Proof
  rpt strip_tac >>
  `CL_Model_TeleFit L sigma TT (MAP (CL_Semantics_interp L sigma) ass)
     (CL_Semantics_interp L sigma r)` by
    metis_tac [CL_Model_Rules_teleFit_of_teleFitPA] >>
  `?X. CL_Model_TeleFit L rho TT (MAP (CL_Semantics_interp L sigma) ass) X` by
    (qpat_assum `CL_SetTheory L` (fn st =>
       qspecl_then [`MAP (CL_Semantics_interp L sigma) ass`, `TT`, `0`,
                    `sigma`, `rho`, `CL_Semantics_interp L sigma r`] mp_tac
         (MATCH_MP CL_Model_teleFit_congr_frame' st)) >> simp []) >>
  `MAP (CL_Semantics_interp L sigma) ass = MAP (CL_Semantics_interp L rho) bs` by
    (irule LIST_EQ >> simp [LENGTH_MAP] >> rpt strip_tac >>
     `x < LENGTH bs` by asm_rewrite_tac [] >>
     qpat_x_assum `!q. q < LENGTH ass ==> _` (qspec_then `x` mp_tac) >>
     simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MAP] >>
     metis_tac []) >>
  metis_tac [CL_Model_Rules_teleFitPA_of_teleFit]
QED

(* Lean: ConLeche.Model.consList_inj_of_length  Model_Inductives_GenRecFit1.lean:274 *)
Theorem CL_Model_consList_inj_of_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(l1:'V list) (l2:'V list) (sigma:num -> 'V).
       LENGTH l1 = LENGTH l2 ==> CL_Semantics_consList l1 sigma = CL_Semantics_consList l2 sigma ==> l1 = l2)
Proof
  rpt strip_tac >>
  drule_then irule CL_Model_list_eq_of_getD >>
  simp [] >> rpt strip_tac >>
  qabbrev_tac `k = LENGTH l1 - 1 - q` >>
  `k < LENGTH l1 /\ k < LENGTH l2 /\
   LENGTH l1 - 1 - k = q /\ LENGTH l2 - 1 - k = q` by
    (qunabbrev_tac `k` >> decide_tac) >>
  `CL_Semantics_consList l1 sigma k = CL_Semantics_consList l2 sigma k` by
    asm_rewrite_tac [] >>
  metis_tac [CL_Semantics_consList_getD_of_lt]
QED
