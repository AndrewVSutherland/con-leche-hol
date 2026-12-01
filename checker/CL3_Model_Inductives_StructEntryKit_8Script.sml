Theory CL3_Model_Inductives_StructEntryKit_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_InstSpine_1 CLT_Verify_ProjTele
  CL_Verify_Subst_1 CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_Verify_Denote CLT_Verify_Denote_VClosed
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_projTele_zero  Model_Inductives_StructEntryKit.lean:1052 *)
Theorem CL_Model_denote_projTele_zero:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (nP:num) (body:CL_Expr) (RA:CL_Term_Term).
    CL_Verify_denote acval env phi (nP + 1) (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP body) =
      SOME RA ==>
    CL_Verify_denote acval env phi 0 (CL_projTele (nP + 1) body) =
      SOME (CL_Semantics_mkPisAV (REPLICATE (nP + 1) (CL_Term_Term_sort 0)) RA)
Proof
  rpt gen_tac >> disch_tac >>
  irule CL_Model_denote_projTele >>
  fs [CL_Expr_instSpine_eq_instSeq, GSYM ADD1, COUNT_LIST_SNOC,
      SNOC_APPEND, CL_fvsD_def, CL_tfvD_def]
QED

(* Lean: ConLeche.Model.DomsBelow.getD_below  Model_Inductives_StructEntryKit.lean:1074 *)
Theorem CL_Model_DomsBelow_getD_below:
  !(k:num) (ds:CL_Term_Term list) (j:num).
    CL_Semantics_DomsBelow k ds ==>
    j < LENGTH ds ==>
    CL_Term_Term_bvarsBelow (k + j) (CL_List_getD ds j CL_Term_instInhabitedTerm)
Proof
  Induct_on `ds` >> simp [] >>
  rpt gen_tac >> Cases_on `j` >>
  simp [CL_Semantics_DomsBelow_def, CL_List_getD_def, oEL_def,
        CL_Option_getD_def, ADD_CLAUSES] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`k + 1`, `n`] mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def, GSYM ADD1, ADD_CLAUSES]
QED
