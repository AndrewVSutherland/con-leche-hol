Theory CL3_Model_Inductives_ClassRecKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Semantics_Kit_1 CLT_SetModel_Ops CL_SetModel_Ops_2
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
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
  CL3_SetModel_UnionRec_1 CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_append_at  Model_Inductives_ClassRecKit.lean:238 *)
Theorem CL_Model_spineFit_append_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds1:CL_Term_Term list) (Ds2:CL_Term_Term list) (sigma:num -> 'V) (xs:'V list) (fs:'V list).
       LENGTH xs = LENGTH Ds1 ==>
       CL_Semantics_SpineFit L sigma (Ds1 ++ Ds2) (xs ++ fs) ==>
       CL_Semantics_SpineFit L sigma Ds1 xs /\
       CL_Semantics_SpineFit L (CL_Semantics_consList xs sigma) Ds2 fs)
Proof
  gen_tac >> strip_tac >> Induct_on `Ds1` >>
  rpt (gen_tac ORELSE disch_tac) >> Cases_on `xs` >>
  gvs [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  first_x_assum (qspecl_then [`Ds2`, `CL_Semantics_cons h' sigma`, `t`, `fs`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.spineFit_congr_domsBelow  Model_Inductives_ClassRecKit.lean:263 *)
Theorem CL_Model_spineFit_congr_domsBelow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (k:num) (sigma:num -> 'V) (sigma':num -> 'V) (bs:'V list).
       CL_Semantics_DomsBelow k Ds ==>
       (!(i:num). i < k ==> sigma i = sigma' i) ==>
       CL_Semantics_SpineFit L sigma Ds bs ==>
       CL_Semantics_SpineFit L sigma' Ds bs)
Proof
  gen_tac >> strip_tac >> Induct_on `Ds` >>
  rpt (gen_tac ORELSE strip_tac) >> Cases_on `bs` >>
  gvs [CL_Semantics_DomsBelow_def, CL_Semantics_SpineFit_def] >>
  conj_tac
  >- (`CL_Semantics_interp L sigma h = CL_Semantics_interp L sigma' h` by
        (qspecl_then [`L`, `h`, `k`, `sigma`, `sigma'`] mp_tac
           CL_Semantics_interp_congr_below >> simp []) >> fs []) >>
  `!i. i < k + 1 ==> CL_Semantics_cons h' sigma i = CL_Semantics_cons h' sigma' i` by
    (Cases >> simp [CL_Semantics_cons_def, GSYM ADD1]) >>
  first_x_assum (qspecl_then [`k + 1`, `CL_Semantics_cons h' sigma`,
    `CL_Semantics_cons h' sigma'`, `t`] mp_tac) >>
  simp []
QED

Theorem classRec_interp_mkAppN:
  CL_SetTheory L ==>
  CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) =
    FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho f)
      (MAP (CL_Semantics_interp L rho) args)
Proof
  simp [CL_Semantics_interp_mkAppN, FOLDL_MAP]
QED

(* Lean: ConLeche.Model.interp_ihShape_congr  Model_Inductives_ClassRecKit.lean:277 *)
Theorem CL_Model_interp_ihShape_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(m:num) (args:CL_Term_Term list) (tele:CL_Term_Term list) (D:num) (sigma:num -> 'V) (sigma':num -> 'V).
       CL_Semantics_DomsBelow D tele ==>
       (!(e:CL_Term_Term). MEM e args ==> CL_Term_Term_bvarsBelow (D + LENGTH tele) e) ==>
       (!(i:num). i < D ==> sigma i = sigma' i) ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L sigma tele bs ==>
          FOLDL (CL_SetTheory_app L) (sigma (D + m))
            (MAP (CL_Semantics_interp L (CL_Semantics_consList bs sigma)) args) =
            FOLDL (CL_SetTheory_app L) (sigma' (D + m))
              (MAP (CL_Semantics_interp L (CL_Semantics_consList bs sigma)) args)) ==>
       CL_Semantics_interp L sigma
         (CL_Semantics_mkLamsAV tele (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH tele + m)) args)) =
         CL_Semantics_interp L sigma'
           (CL_Semantics_mkLamsAV tele (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH tele + m)) args)))
Proof
  gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on `tele`
  >- (simp [CL_Semantics_mkLamsAV_def, CL_Semantics_DomsBelow_def,
            classRec_interp_mkAppN, CL_Semantics_interp_def] >>
      rpt (gen_tac ORELSE disch_tac) >>
      `MAP (CL_Semantics_interp L sigma') args =
       MAP (CL_Semantics_interp L sigma) args` by
        (simp [MAP_EQ_f] >> gen_tac >> strip_tac >>
         qspecl_then [`L`, `e`, `D`, `sigma`, `sigma'`] mp_tac
           CL_Semantics_interp_congr_below >> simp []) >>
      qpat_x_assum `!bs. CL_Semantics_SpineFit _ _ _ _ ==> _`
        (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `CL_Semantics_mkLamsAV (A :: tele) _` >>
  `D + SUC (LENGTH tele) = D + 1 + LENGTH tele` by decide_tac >>
  fs [CL_Semantics_DomsBelow_def] >>
  `CL_Semantics_interp L sigma' A = CL_Semantics_interp L sigma A` by
    (qspecl_then [`L`, `A`, `D`, `sigma`, `sigma'`] mp_tac
       CL_Semantics_interp_congr_below >> simp []) >>
  simp [CL_Semantics_mkLamsAV_def, CL_Semantics_interp_def] >>
  irule CL_SetModel_lamV_congr >> simp [] >> gen_tac >> disch_tac >>
  `!i. i < D + 1 ==> CL_Semantics_cons x sigma i = CL_Semantics_cons x sigma' i` by
    (Cases >> simp [CL_Semantics_cons_def, GSYM ADD1]) >>
  qpat_x_assum `!d s s'. _`
    (qspecl_then [`D + 1`, `CL_Semantics_cons x sigma`,
      `CL_Semantics_cons x sigma'`] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- fs [GSYM ADD1, ADD_CLAUSES] >>
  impl_tac >- simp [] >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!bs. CL_Semantics_SpineFit _ _ (A :: tele) _ ==> _`
        (qspec_then `x :: bs` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
            CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES]) >>
  simp [GSYM ADD1, ADD_CLAUSES]
QED
