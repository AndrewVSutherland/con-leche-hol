Theory CL3_Model_Inductives_BlockRuleFit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Term_Syntax CLT_Verify_Denote_VClosed CLT_Verify_Level CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_BlockRuleFit_1 CL3_Model_Inductives_BlockRuleFit_2 CL3_Model_Inductives_BlockRuleFit_3
  CL3_Model_Inductives_BlockRuleFit_4 CL3_Model_Inductives_BlockRuleFit_5 CL3_Model_Inductives_BlockRuleFit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mkLamsAV_length_inj  Model_Inductives_BlockRuleFit.lean:629 *)
Theorem CL_Model_mkLamsAV_length_inj:
  !(lds:CL_Term_Term list) (lds':CL_Term_Term list) (A:CL_Term_Term) (A':CL_Term_Term).
    LENGTH lds = LENGTH lds' ==>
    CL_Semantics_mkLamsAV lds A = CL_Semantics_mkLamsAV lds' A' ==>
    lds = lds' /\ A = A'
Proof
  Induct_on `lds` >> Cases_on `lds'` >>
  simp [CL_Semantics_mkLamsAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.domsBelow_getD  Model_Inductives_BlockRuleFit.lean:666 *)
Theorem CL_Model_domsBelow_getD:
  !(m:num) (Fs:CL_Term_Term list).
    CL_Semantics_DomsBelow m Fs ==>
    (!(q:num).
       q < LENGTH Fs ==> CL_Term_Term_bvarsBelow (m + q) (CL_List_getD Fs q CL_Term_instInhabitedTerm))
Proof
  Induct_on `Fs` >- simp [] >>
  rpt gen_tac >> simp [CL_Semantics_DomsBelow_def] >> strip_tac >>
  gen_tac >> Cases_on `q`
  >- fs [CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  simp [CL_List_getD_def, oEL_def] >> strip_tac >>
  qpat_x_assum `!k. _` (qspec_then `m + 1` mp_tac) >>
  impl_tac >- fs [] >>
  disch_then (qspec_then `n` mp_tac) >>
  asm_simp_tac std_ss [CL_List_getD_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED
