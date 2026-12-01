Theory CL3_Model_Env_BlockLfp_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_SetModel_Ops CLT_SetTheory_Core
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_Empty CLT_Kernel_Name
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Graphs_1
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeFam_app  Model_Env_BlockLfp.lean:303 *)
Theorem CL_Model_holeFam_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (ass:'V list) (g:'V list -> 'V).
       CL_Semantics_SpineFit L rho Fs ass ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) ass = g ass)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> qid_spec_tac `rho` >>
  Induct_on `Fs` >> rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Model_holeFam_def, CL_Semantics_SpineFit_def] >>
  strip_tac >> simp [CL_SetModel_app_lamV] >>
  first_x_assum irule >> simp []
QED

Theorem blockLfp_lamV_point:
  !L A FF. CL_SetTheory L ==>
    (CL_SetModel_lamV L A FF = CL_SetTheory_pt L <=>
     !x. L.Mem x A ==> FF x = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> strip_tac >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      metis_tac [CL_SetModel_app_lamV, CL_SetTheory_app_pt])
  >> metis_tac [CL_SetModel_lamV_eq_pt]
QED

(* Lean: ConLeche.Model.holeFam_eq_pt_iff  Model_Env_BlockLfp.lean:315 *)
Theorem CL_Model_holeFam_eq_pt_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (g:'V list -> 'V) (g':'V list -> 'V).
       (!(vs:'V list). CL_Semantics_SpineFit L rho Fs vs ==> g vs <> CL_SetTheory_pt L) ==>
       (!(vs:'V list). CL_Semantics_SpineFit L rho Fs vs ==> g' vs <> CL_SetTheory_pt L) ==>
       (CL_Model_holeFam L rho Fs g = CL_SetTheory_pt L <=>
          CL_Model_holeFam L rho Fs g' = CL_SetTheory_pt L))
Proof
  gen_tac >> disch_tac >> gen_tac >> qid_spec_tac `rho` >>
  Induct_on `Fs`
  >- (rpt gen_tac >> disch_tac >> disch_tac >>
      qpat_x_assum `!vs. _ ==> g vs <> _` (qspec_then `[]` mp_tac) >>
      qpat_x_assum `!vs. _ ==> g' vs <> _` (qspec_then `[]` mp_tac) >>
      simp [CL_Model_holeFam_def, CL_Semantics_SpineFit_def])
  >> rpt gen_tac >> disch_tac >> disch_tac >>
  simp [CL_Model_holeFam_def, blockLfp_lamV_point] >>
  `!x. L.Mem x (CL_Semantics_interp L rho h) ==>
      (CL_Model_holeFam L (CL_Semantics_cons x rho) Fs (\vs. g (x::vs)) = CL_SetTheory_pt L <=>
       CL_Model_holeFam L (CL_Semantics_cons x rho) Fs (\vs. g' (x::vs)) = CL_SetTheory_pt L)`
    by (rpt gen_tac >> disch_tac >>
        qpat_x_assum `!rho g g'. _` (qspecl_then [`CL_Semantics_cons x rho`, `\vs. g (x::vs)`, `\vs. g' (x::vs)`] mp_tac) >>
        simp [] >>
        impl_tac >- (rpt strip_tac >> qpat_x_assum `!vs. _ ==> g vs <> _`
                       (qspec_then `x::vs` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
        impl_tac >- (rpt strip_tac >> qpat_x_assum `!vs. _ ==> g' vs <> _`
                       (qspec_then `x::vs` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
        simp []) >>
  eq_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum `!x. _ ==> (_ <=> _)` (qspec_then `a` mp_tac) >>
  first_x_assum (qspec_then `a` mp_tac) >> simp []
QED

Theorem blockLfp_app_graph_off:
  !L FF A a. CL_SetTheory L ==> ~L.Mem a A ==>
    CL_SetTheory_app L (CL_SetTheory_graph L FF A) a = CL_SetTheory_empty L
Proof
  rpt gen_tac >> rpt disch_tac >>
  simp [CL_SetTheory_app_def, CL_SetTheory_graph_ne_pt] >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    let val laws = CONJUNCTS (REWRITE_RULE [CL_SetTheory_def] th)
    in assume_tac th >> irule (hd laws) >> simp [List.nth (laws, 2),
       CL_SetTheory_mem_sep, CL_SetTheory_mem_graph, CL_SetTheory_not_mem_empty] end) >>
  metis_tac [CL_SetTheory_kpair_inj_left]
QED

Theorem blockLfp_app_lamV_off:
  !L A FF a. CL_SetTheory L ==> ~L.Mem a A ==>
    CL_SetTheory_app L (CL_SetModel_lamV L A FF) a =
    if CL_SetModel_lamV L A FF = CL_SetTheory_pt L then CL_SetTheory_pt L
    else CL_SetTheory_empty L
Proof
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_SetModel_lamV L A FF = CL_SetTheory_pt L` >>
  simp [CL_SetTheory_app_pt] >>
  drule_all CL_SetModel_lamV_eq_graph >>
  disch_then SUBST1_TAC >> simp [blockLfp_app_graph_off]
QED

(* Lean: ConLeche.Model.holeFam_foldl_nofit  Model_Env_BlockLfp.lean:338 *)
Theorem CL_Model_holeFam_foldl_nofit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (vs:'V list) (g:'V list -> 'V) (g':'V list -> 'V).
       (!(vs1:'V list). CL_Semantics_SpineFit L rho Fs vs1 ==> g vs1 <> CL_SetTheory_pt L) ==>
       (!(vs1:'V list). CL_Semantics_SpineFit L rho Fs vs1 ==> g' vs1 <> CL_SetTheory_pt L) ==>
       LENGTH vs = LENGTH Fs ==>
       ~CL_Semantics_SpineFit L rho Fs vs ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) vs =
         FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g') vs)
Proof
  gen_tac >> disch_tac >> gen_tac >> qid_spec_tac `rho` >>
  Induct_on `Fs` >> rpt gen_tac >> Cases_on `vs` >>
  simp [CL_Semantics_SpineFit_def] >> rpt disch_tac >>
  Cases_on `L.Mem h' (CL_Semantics_interp L rho h)`
  >- (fs [CL_Model_holeFam_def, CL_SetModel_app_lamV] >>
      first_x_assum (qspecl_then [`CL_Semantics_cons h' rho`, `t`,
        `\ws. g (h'::ws)`, `\ws. g' (h'::ws)`] mp_tac) >>
      simp [] >>
      impl_tac >- (rpt strip_tac >> qpat_x_assum `!ws. _ ==> g ws <> _`
                    (qspec_then `h'::vs1` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
      impl_tac >- (rpt strip_tac >> qpat_x_assum `!ws. _ ==> g' ws <> _`
                    (qspec_then `h'::vs1` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
      simp [])
  >> `CL_Model_holeFam L rho (h::Fs) g = CL_SetTheory_pt L <=>
      CL_Model_holeFam L rho (h::Fs) g' = CL_SetTheory_pt L`
       by (mp_tac (Q.SPEC `L` CL_Model_holeFam_eq_pt_iff) >> simp [] >>
           disch_then (qspecl_then [`rho`, `h::Fs`, `g`, `g'`] mp_tac) >> simp []) >>
  fs [CL_Model_holeFam_def, blockLfp_app_lamV_off]
QED

(* Lean: ConLeche.Model.LfpDatum.holeVal_app  Model_Env_BlockLfp.lean:367 *)
Theorem CL_Model_LfpDatum_holeVal_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (m:num) (is:'V list).
       CL_Semantics_SpineFit L rhop (D.ids m psi) is ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_LfpDatum_holeVal L D psi rhop X m) is =
         CL_SetTheory_app L (X m) (CL_Semantics_tupW L (D.u m psi) is))
Proof
  simp [CL_Model_LfpDatum_holeVal_def, CL_Model_holeFam_app]
QED
