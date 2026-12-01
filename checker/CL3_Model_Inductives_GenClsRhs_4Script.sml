Theory CL3_Model_Inductives_GenClsRhs_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Tower_TowerKit CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_GenClsRhs_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genIhAV_eq_mkLamsAV  Model_Inductives_GenClsRhs.lean:476 *)
Theorem CL_Model_genIhAV_eq_mkLamsAV:
  !(KK:num) (rP:num) (D:num) (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
    CL_Model_genIhAV KK rP D q =
      CL_Semantics_mkLamsAV (FST (SND q))
        (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH (FST (SND q)) + (KK - 1 - FST q)))
           (CL_Semantics_prefVarsAV rP (D - rP + LENGTH (FST (SND q))) ++
              (FST (SND (SND q)) ++ [SND (SND (SND q))])))
Proof
  REWRITE_TAC [CL_Model_genIhAV_def]
QED
