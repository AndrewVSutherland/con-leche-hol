Theory CL3_Model_Env_BlockLfp_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_Term_Syntax CLT_Semantics_Tower_TowerKit CLT_Term_Subst
  CLT_SetModel_TupleTower CLT_Semantics_Interp CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.holeVal  Model_Env_BlockLfp.lean:192 *)
Definition CL_Model_LfpDatum_holeVal_def:
  (CL_Model_LfpDatum_holeVal : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (X:num -> 'V)
    (m:num) =
    CL_Model_holeFam L rhop (D.ids m psi)
      (\(vs:'V list). CL_SetTheory_app L (X m) (CL_Semantics_tupW L (D.u m psi) vs))
End

(* Lean: ConLeche.Model.LfpDatum.frame  Model_Env_BlockLfp.lean:199 *)
Definition CL_Model_LfpDatum_frame_def:
  (CL_Model_LfpDatum_frame : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (X:num -> 'V) =
    CL_Semantics_consList (MAP (CL_Model_LfpDatum_holeVal L D psi rhop X) (COUNT_LIST D.k)) rhop
End

(* Lean: ConLeche.Model.LfpDatum.holeTys  Model_Env_BlockLfp.lean:205 *)
Definition CL_Model_LfpDatum_holeTys_def:
  (CL_Model_LfpDatum_holeTys : 'V CL_Model_LfpDatum -> (CL_Name -> num) -> CL_Term_Term list)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num) =
    MAP
      (\(m:num). CL_Term_Term_liftN m (CL_Semantics_mkPisAV (D.ids m psi) (CL_Term_Term_sort (D.w psi))) 0)
      (COUNT_LIST D.k)
End

(* Lean: ConLeche.Model.LfpDatum.holeTys_length  Model_Env_BlockLfp.lean:211 *)
Theorem CL_Model_LfpDatum_holeTys_length:
  !(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num). LENGTH (CL_Model_LfpDatum_holeTys D psi) = D.k
Proof
  simp [CL_Model_LfpDatum_holeTys_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.LfpDatum.HFits  Model_Env_BlockLfp.lean:214 *)
Definition CL_Model_LfpDatum_HFits_def:
  (CL_Model_LfpDatum_HFits : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> 'V -> num -> num -> 'V list -> bool)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (X:num -> 'V)
    (t:'V)
    (c:num)
    (j:num)
    (fs:'V list) <=>
    j < D.nctors c /\
    CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhop X) (D.fields psi c j) fs /\
    (!(l:num).
       l < LENGTH (D.ids c psi) ==>
       (?(e:CL_Term_Term).
          oEL l (D.resIdx psi c j) = SOME e /\
          CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X)) e =
            CL_SetTheory_Tower_projS L l t))
End
