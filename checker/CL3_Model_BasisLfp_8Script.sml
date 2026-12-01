Theory CL3_Model_BasisLfp_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CL_SetTheory_Core_1 CL_SetTheory_Derive_Pt_1
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg
  CL_SetTheory_Derive_Empty_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
  CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.emptyLfp_clause  Model_BasisLfp.lean:227 *)
Theorem CL_Model_emptyLfp_clause:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (nm:CL_Name) (w:num).
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (acval nm psi) = CL_SetTheory_empty L) ==>
       CL_Model_LfpClause L acval (CL_Model_emptyLfp L nm w))
Proof
  rpt strip_tac
  >> simp [CL_Model_emptyLfp_def]
  >> drule CL_Model_lfp0_clause
  >> disch_then (qspecl_then
       [`nm`, `\psi. w`, `\x. CL_SetTheory_empty L`, `\s j fs. F`,
        `\j fs. CL_SetTheory_unitAt L w`, `0`, `\j. nm`, `\j. []`,
        `acval`, `\psi. CL_SetTheory_empty L`] irule)
  >> simp [CL_SetTheory_empty_mem_strictU, CL_SetTheory_not_mem_empty,
           CL_SetTheory_Subset_refl, CL_SetTheory_Subset_def,
           CL_SetTheory_unitAt_zero, CL_SetTheory_unitAt_pos,
           GSYM CL_SetTheory_pt_ne_empty, CL_SetTheory_empty_mem_tg]
  >> qexists_tac `CL_SetTheory_empty L`
  >> simp [CL_SetTheory_empty_mem_tg]
QED
