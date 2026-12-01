Theory CL3_Semantics_Tower_TowerKit_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Univ_1 CLT_SetModel_TupleTower CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.fitsS_teleOfFields  Semantics_Tower_TowerKit.lean:158 *)
Theorem CL_Semantics_fitsS_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_SetTheory_Tower_FitsS L (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs) ass <=>
         CL_Semantics_SpineFit L rho Fs ass)
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >>
  rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_teleOfFields_def, CL_SetTheory_Tower_FitsS_def,
        CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Semantics.teleNth_teleOfFields  Semantics_Tower_TowerKit.lean:169 *)
Theorem CL_Semantics_teleNth_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (i:num).
       i < LENGTH Fs ==>
       (!(pre:'V list).
          LENGTH pre = i ==>
          CL_SetTheory_Tower_teleNth L (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs) i pre =
            CL_Semantics_interp L (CL_Semantics_consList pre rho) (EL i Fs)))
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >>
  simp [] >> rpt strip_tac >> Cases_on `i` >> Cases_on `pre` >>
  gvs [CL_Semantics_teleOfFields_def, CL_SetTheory_Tower_teleNth_def,
        CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.boundS_teleOfFields  Semantics_Tower_TowerKit.lean:181 *)
Theorem CL_Semantics_boundS_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_SetTheory_Tower_BoundS L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs) <=>
         CL_Semantics_FieldsBound L w rho Fs)
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_teleOfFields_def, CL_SetTheory_Tower_BoundS_def,
        CL_Semantics_FieldsBound_def]
QED

(* Lean: ConLeche.Semantics.propS_teleOfFields  Semantics_Tower_TowerKit.lean:191 *)
Theorem CL_Semantics_propS_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_SetTheory_Tower_PropS L (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs) <=>
         CL_Semantics_FieldsBound L 0 rho Fs)
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_teleOfFields_def, CL_SetTheory_Tower_PropS_def,
        CL_Semantics_FieldsBound_def, CL_SetTheory_univ_zero]
QED

Theorem CL_Semantics_teleOfFields_ok:
  !(L:'V CL_SetTheory_ops) (Fs:CL_Term_Term list) (rho:num -> 'V).
    CL_TeleS_ok (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)
Proof
  gen_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil, CL_TeleS_ok_cons]
QED

(* Lean: ConLeche.Semantics.mkTower_mem_teleOfFields  Semantics_Tower_TowerKit.lean:207 *)
Theorem CL_Semantics_mkTower_mem_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
          CL_Semantics_SpineFit L rho Fs ass ==>
          L.Mem (CL_SetTheory_Tower_mkTower L ass)
            (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))))
Proof
  rpt strip_tac >> irule CL_SetTheory_Tower_mkTower_mem >>
  simp [CL_Semantics_teleOfFields_ok, CL_Semantics_fitsS_teleOfFields]
QED

(* Lean: ConLeche.Semantics.pt_mem_tower_teleOfFields  Semantics_Tower_TowerKit.lean:215 *)
Theorem CL_Semantics_pt_mem_tower_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==>
       L.Mem (CL_SetTheory_pt L)
         (CL_SetTheory_Tower_towerSet L 0 (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)))
Proof
  rpt strip_tac >> irule CL_SetTheory_Tower_pt_mem_tower >>
  simp [CL_Semantics_teleOfFields_ok, CL_Semantics_fitsS_teleOfFields] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.towerSet_elim_teleOfFields  Semantics_Tower_TowerKit.lean:222 *)
Theorem CL_Semantics_towerSet_elim_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rho:num -> 'V) (x:'V).
          L.Mem x (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)) ==>
          CL_Semantics_SpineFit L rho Fs (CL_SetTheory_Tower_projList L (LENGTH Fs) x) /\
          x = CL_SetTheory_Tower_mkTower L (CL_SetTheory_Tower_projList L (LENGTH Fs) x)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [GSYM CL_Semantics_fitsS_teleOfFields] >>
  metis_tac [CL_SetTheory_Tower_towerSet_elim, CL_Semantics_teleOfFields_ok]
QED

(* Lean: ConLeche.Semantics.projS_mem_teleOfFields  Semantics_Tower_TowerKit.lean:233 *)
Theorem CL_Semantics_projS_mem_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V) (x:'V).
       (w = 0 ==> CL_Semantics_FieldsBound L 0 rho Fs) ==>
       L.Mem x (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)) ==>
       (!(i:num).
          i < LENGTH Fs ==>
          L.Mem (CL_SetTheory_Tower_projS L i x)
            (CL_Semantics_interp L (CL_Semantics_consList (CL_SetTheory_Tower_projList L i x) rho) (EL i Fs))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qsuff_tac `L.Mem (CL_SetTheory_Tower_projS L i x)
    (CL_SetTheory_Tower_teleNth L (LENGTH Fs)
       (CL_Semantics_teleOfFields L rho Fs) i (CL_SetTheory_Tower_projList L i x))`
  >- simp [CL_Semantics_teleNth_teleOfFields, CL_SetTheory_Tower_projList_length] >>
  Cases_on `w` >> gvs []
  >- (irule CL_SetTheory_Tower_projS_mem_zero >>
      simp [CL_Semantics_teleOfFields_ok, CL_Semantics_propS_teleOfFields]) >>
  irule CL_SetTheory_Tower_projS_mem >> simp [CL_Semantics_teleOfFields_ok] >>
  metis_tac [numTheory.NOT_SUC]
QED

(* Lean: ConLeche.Semantics.towerSet_univ_teleOfFields  Semantics_Tower_TowerKit.lean:251 *)
Theorem CL_Semantics_towerSet_univ_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsBound L w rho Fs ==>
       L.Mem (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
         (CL_SetTheory_univ L w))
Proof
  rpt strip_tac >> irule CL_SetTheory_Tower_towerSet_mem_univ >>
  simp [CL_Semantics_teleOfFields_ok, CL_Semantics_boundS_teleOfFields]
QED

(* Lean: ConLeche.Semantics.towerSet_zero_univZero_teleOfFields  Semantics_Tower_TowerKit.lean:258 *)
Theorem CL_Semantics_towerSet_zero_univZero_teleOfFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V).
       L.Mem (CL_SetTheory_Tower_towerSet L 0 (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
         (CL_SetTheory_univZero L))
Proof
  rpt strip_tac >> irule CL_SetTheory_Tower_towerSet_zero_mem_univZero >>
  simp [CL_Semantics_teleOfFields_ok]
QED
