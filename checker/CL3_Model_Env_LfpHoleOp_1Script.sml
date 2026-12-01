Theory CL3_Model_Env_LfpHoleOp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetModel_Ops CLT_SetTheory_Core CLT_Semantics_Tower_TowerKit CL_Semantics_Interp_1
  CLT_Term_Subst CL_Semantics_Kit_1 CL_SetModel_Ops_2 CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3
  CLT_Kernel_Name CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.interp_mkLamsAV_holeFam  Model_Env_LfpHoleOp.lean:42 *)
Theorem CL_Model_interp_mkLamsAV_holeFam:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (Ts:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_mkLamsAV Ts b) =
         CL_Model_holeFam L rho Ts (\(vs:'V list). CL_Semantics_interp L (CL_Semantics_consList vs rho) b))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `Ts` >>
  simp [CL_Semantics_mkLamsAV_def, CL_Semantics_interp_def,
        CL_Model_holeFam_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Model.holeFam_liftFields  Model_Env_LfpHoleOp.lean:54 *)
Theorem CL_Model_holeFam_liftFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (Ts:CL_Term_Term list) (k:num) (sigma:num -> 'V) (g:'V list -> 'V).
       CL_Model_holeFam L sigma (CL_Semantics_liftFields n k Ts) g =
         CL_Model_holeFam L (CL_Semantics_shiftE n k sigma) Ts g)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `Ts` >>
  asm_simp_tac (srw_ss())
    [CL_Semantics_liftFields_def, CL_Model_holeFam_def,
     CL_Semantics_interp_liftN, CL_Semantics_cons_shiftE]
QED

(* Lean: ConLeche.Model.holeFam_congr  Model_Env_LfpHoleOp.lean:64 *)
Theorem CL_Model_holeFam_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Ts:CL_Term_Term list) (g:'V list -> 'V) (g':'V list -> 'V).
       (!(vs:'V list). CL_Semantics_SpineFit L rho Ts vs ==> g vs = g' vs) ==>
       CL_Model_holeFam L rho Ts g = CL_Model_holeFam L rho Ts g')
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `g'` >> qid_spec_tac `g` >> qid_spec_tac `rho` >>
  Induct_on `Ts` >-
    (simp [CL_Model_holeFam_def] >> metis_tac [CL_Semantics_SpineFit_def]) >>
  simp [CL_Model_holeFam_def] >> rpt strip_tac >>
  irule CL_SetModel_lamV_congr >> simp [] >> rpt strip_tac >>
  first_x_assum irule >> rpt strip_tac >>
  metis_tac [CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Model.holeFam_foldl_prefix  Model_Env_LfpHoleOp.lean:72 *)
Theorem CL_Model_holeFam_foldl_prefix:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (A:CL_Term_Term list) (ps:'V list) (B:CL_Term_Term list) (g:'V list -> 'V).
       CL_Semantics_SpineFit L rho A ps ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho (A ++ B) g) ps =
         CL_Model_holeFam L (CL_Semantics_consList ps rho) B (\(bs:'V list). g (ps ++ bs)))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `g` >> qid_spec_tac `B` >> qid_spec_tac `ps` >> qid_spec_tac `rho` >>
  Induct_on `A` >>
  rpt gen_tac >> Cases_on `ps` >>
  simp [ETA_AX, CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
        CL_Model_holeFam_def] >>
  rpt strip_tac >> asm_simp_tac (srw_ss()) [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Model.LfpDatum.holeTm  Model_Env_LfpHoleOp.lean:92 *)
Definition CL_Model_LfpDatum_holeTm_def:
  (CL_Model_LfpDatum_holeTm : 'V CL_Model_LfpDatum -> (CL_Name -> num) -> num -> CL_Term_Term)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (m:num) =
    CL_Semantics_holeTmAV (D.u m psi) m (D.ids m psi)
End

(* Lean: ConLeche.Model.LfpDatum.holeChains  Model_Env_LfpHoleOp.lean:97 *)
Definition CL_Model_LfpDatum_holeChains_def:
  (CL_Model_LfpDatum_holeChains : 'V CL_Model_LfpDatum -> (CL_Name -> num) -> num -> CL_Term_Term list list)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num) =
    CL_Semantics_holeChs D.k (CL_Model_LfpDatum_holeTm D psi) (\(c:num). LENGTH (D.ids c psi))
      (\(c:num). MAP (D.fields psi c) (COUNT_LIST (D.nctors c)))
      (\(c:num). MAP (D.resIdx psi c) (COUNT_LIST (D.nctors c)))
End
