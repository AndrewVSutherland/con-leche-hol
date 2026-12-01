Theory CL3_Model_Inductives_FixKit_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL_Verify_Denote_Inst_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.liftFields_zero  Model_Inductives_FixKit.lean:1143 *)
Theorem CL_Model_liftFields_zero:
  !(k:num) (Fs:CL_Term_Term list). CL_Semantics_liftFields 0 k Fs = Fs
Proof
  Induct_on `Fs` >> simp [CL_Semantics_liftFields_def, CL_Term_Term_liftN_zero]
QED

(* Lean: ConLeche.Model.rChains_single_nil  Model_Inductives_FixKit.lean:1149 *)
Theorem CL_Model_rChains_single_nil:
  !(Fs:CL_Term_Term list). CL_Semantics_rChains 0 0 [Fs] [[]] = [Fs ++ [CL_Semantics_idxEqAV []]]
Proof
  simp [CL_Semantics_rChains_def, CL_Semantics_rChain_def,
        CL_Semantics_idxEqsAt_def, COUNT_LIST_def, CL_Model_liftFields_zero]
QED
