Theory CL3_Model_Inductives_StructEntryKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT_Verify_Denote_VClosed
  CLT_Verify_ProjTele CLT_Verify_Shift CL_Kernel_CoreDefs_1 CL_Kernel_ExprOps_1 CL_Semantics_Interp_1
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_WellDenoted_1 CLT_SetTheory_Derive_Sigma CL3_Model_IndFrame_1 CL3_Model_IndFrame_2
  CL3_Model_IndTele_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_Verify_Denote_TeleOpen_1 CL3_Verify_Inductives_DirectGen_1
  CL3_Verify_Inductives_DirectGen_2 CL3_Semantics_Skeleton_1 CL3_Semantics_Interp_1
  CL3_Model_Inductives_StructEntryKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_projNV_tower  Model_Inductives_StructEntryKit.lean:166 *)
Theorem CL_Model_wellDenoted_projNV_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (i:num) (Fs:CL_Term_Term list) (rho':num -> 'V) (x:'V) (e:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_FieldsBound L w rho' Fs ==>
       L.Mem x (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho' Fs)) ==>
       CL_Semantics_WellDenoted L rho e ==>
       CL_Semantics_interp L rho e = x ==>
       i < LENGTH Fs ==>
       CL_Semantics_WellDenoted L rho (CL_Verify_projNV i e))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `i` >>
  Cases_on `Fs` >>
  simp [CL_Verify_projNV_def, CL_Semantics_FieldsBound_def,
        CL_Semantics_teleOfFields_def, CL_SetTheory_Tower_towerSet_def,
        GSYM ADD1] >> rpt strip_tac >>
  qabbrev_tac `A = CL_Semantics_interp L rho' h` >>
  qabbrev_tac `Bf = \a. CL_SetTheory_Tower_towerSet L w (LENGTH t)
                           (CL_Semantics_teleOfFields L (CL_Semantics_cons a rho') t)` >>
  `!a. L.Mem a A ==> L.Mem (Bf a) (CL_SetTheory_univ L w)` by
    (simp [Abbr `Bf`] >> rpt strip_tac >>
     irule CL_Semantics_towerSet_univ_teleOfFields >> simp [])
  >- (simp [CL_Semantics_WellDenoted_fst] >>
      qexistsl_tac [`w`, `w`, `A`, `Bf`] >> simp [MAX_IDEM]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e)` by
    (simp [CL_Semantics_WellDenoted_snd] >>
     qexistsl_tac [`w`, `w`, `A`, `Bf`] >> simp [MAX_IDEM]) >>
  qabbrev_tac `x = CL_Semantics_interp L rho e` >>
  `L.Mem (CL_SetTheory_sfst L x) A` by
    (drule_then (qspecl_then [`w`, `w`, `A`, `x`, `Bf`] mp_tac)
       CL_Semantics_sfst_mem_gen >> simp [MAX_IDEM]) >>
  `L.Mem (CL_SetTheory_ssnd L x) (Bf (CL_SetTheory_sfst L x))` by
    (drule_then (qspecl_then [`w`, `w`, `A`, `x`, `Bf`] mp_tac)
       CL_Semantics_ssnd_mem_gen >> simp [MAX_IDEM]) >>
  first_x_assum (qspecl_then
    [`t`, `CL_Semantics_cons (CL_SetTheory_sfst L x) rho'`,
     `CL_SetTheory_ssnd L x`, `CL_Term_Term_snd e`, `rho`] mp_tac) >>
  fs [Abbr `Bf`, Abbr `x`, CL_Semantics_interp_snd]
QED
