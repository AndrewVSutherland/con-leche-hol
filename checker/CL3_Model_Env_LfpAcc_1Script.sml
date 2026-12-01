Theory CL3_Model_Env_LfpAcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Graphs_1 CLT_Term_Syntax CLT_Semantics_Interp CL_SetModel_Ops_3 CLT_SetModel_Ops
  CL3_SetTheory_Derive_Graphs_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.foldlApp_empty  Model_Env_LfpAcc.lean:51 *)
Theorem CL_Model_foldlApp_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:'V list). FOLDL (CL_SetTheory_app L) (CL_SetTheory_empty L) vs = CL_SetTheory_empty L)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [CL_SetTheory_app_empty]
QED

(* Lean: ConLeche.Model.foldlApp_pt  Model_Env_LfpAcc.lean:58 *)
Theorem CL_Model_foldlApp_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:'V list). FOLDL (CL_SetTheory_app L) (CL_SetTheory_pt L) vs = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.holeFam_foldl_full  Model_Env_LfpAcc.lean:65 *)
Theorem CL_Model_holeFam_foldl_full:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (vs:'V list) (g:'V list -> 'V).
       LENGTH vs = LENGTH Fs ==>
       CL_Semantics_SpineFit L rho Fs vs /\
       FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) vs = g vs \/
       ~CL_Semantics_SpineFit L rho Fs vs /\
       (FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) vs = CL_SetTheory_empty L \/
        FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) vs = CL_SetTheory_pt L))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `g` >> qid_spec_tac `vs` >> qid_spec_tac `rho` >> qid_spec_tac `Fs` >>
  Induct >- (gen_tac >> Cases >> simp [CL_Semantics_SpineFit_def, CL_Model_holeFam_def]) >>
  map_every Q.X_GEN_TAC [`FF`, `rho`] >>
  Cases_on `vs` >- simp [] >>
  rename1 `a::vs` >>
  simp [CL_Model_holeFam_def, CL_Semantics_SpineFit_def] >>
  gen_tac >> strip_tac >>
  Cases_on `L.Mem a (CL_Semantics_interp L rho FF)`
  >- (simp [CL_SetModel_app_lamV] >>
      first_x_assum (qspecl_then [`CL_Semantics_cons a rho`, `vs`, `\xs. g (a::xs)`] mp_tac) >>
      simp []) >>
  simp [] >>
  qabbrev_tac `A = CL_Semantics_interp L rho FF` >>
  qabbrev_tac `f = \x. CL_Model_holeFam L (CL_Semantics_cons x rho) Fs (\xs. g (x::xs))` >>
  Cases_on `CL_SetModel_lamV L A f = CL_SetTheory_pt L`
  >- simp [CL_SetTheory_app_pt, CL_Model_foldlApp_pt] >>
  `CL_SetModel_lamV L A f = CL_SetTheory_graph L f A` by metis_tac [CL_SetModel_lamV_eq_graph] >>
  simp [CL_SetTheory_app_graph_of_not_mem, CL_Model_foldlApp_empty]
QED
