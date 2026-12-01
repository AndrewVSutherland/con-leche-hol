Theory CL3_Semantics_Tower_SumTower_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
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
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.caseAVAt_below  Semantics_Tower_SumTower.lean:1927 *)
Theorem CL_Semantics_caseAVAt_below:
  !(w:num) (KK:num) (Ts:CL_Term_Term list) (d:num) (kx:CL_Term_Term).
    (!(TT:CL_Term_Term). MEM TT Ts ==> CL_Term_Term_bvarsBelow KK TT) ==>
    CL_Term_Term_bvarsBelow (KK + d) kx ==>
    CL_Term_Term_bvarsBelow (KK + d) (CL_Semantics_caseAVAt w Ts d kx)
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Semantics_caseAVAt_def, CL_Term_Term_bvarsBelow_def] >>
  rpt strip_tac >> irule CL_Semantics_natRecAV_below >>
  simp [CL_Semantics_natSortMotiveAV_below, CL_Semantics_natAV_def,
        CL_Term_Term_bvarsBelow_def, GSYM ADD_ASSOC]
  >- (irule CL_Semantics_VExprAux_bvarsBelow_liftN >> metis_tac []) >>
  first_x_assum irule >> simp [CL_Term_Term_bvarsBelow_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.towers_below  Semantics_Tower_SumTower.lean:1945 *)
Theorem CL_Semantics_towers_below:
  !(w:num) (KK:num) (Fss:CL_Term_Term list list).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    (!(TT:CL_Term_Term). MEM TT (MAP (CL_Semantics_towerBodyAV w) Fss) ==> CL_Term_Term_bvarsBelow KK TT)
Proof
  simp [MEM_MAP] >> metis_tac [CL_Semantics_towerBodyAV_below]
QED

(* Lean: ConLeche.Semantics.sumBodyAVPos_below  Semantics_Tower_SumTower.lean:1952 *)
Theorem CL_Semantics_sumBodyAVPos_below:
  !(w:num) (KK:num) (Fss:CL_Term_Term list list).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    CL_Term_Term_bvarsBelow KK (CL_Semantics_sumBodyAVPos w Fss)
Proof
  simp [CL_Semantics_sumBodyAVPos_def, CL_Term_Term_bvarsBelow_def,
        CL_Semantics_natAV_def] >> rpt strip_tac >>
  irule CL_Semantics_caseAVAt_below >> simp [CL_Term_Term_bvarsBelow_def] >>
  metis_tac [CL_Semantics_towers_below]
QED

(* Lean: ConLeche.Semantics.sqSumBodyAV_below  Semantics_Tower_SumTower.lean:1960 *)
Theorem CL_Semantics_sqSumBodyAV_below:
  !(KK:num) (Fss:CL_Term_Term list list).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    CL_Term_Term_bvarsBelow KK (CL_Semantics_sqSumBodyAV Fss)
Proof
  simp [CL_Semantics_sqSumBodyAV_def, CL_Semantics_negAV_def,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_natAV_def] >> rpt strip_tac >>
  irule CL_Semantics_caseAVAt_below >> simp [CL_Term_Term_bvarsBelow_def] >>
  metis_tac [CL_Semantics_towers_below]
QED

(* Lean: ConLeche.Semantics.sumBodyAV_below  Semantics_Tower_SumTower.lean:1968 *)
Theorem CL_Semantics_sumBodyAV_below:
  !(w:num) (KK:num) (Fss:CL_Term_Term list list).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    CL_Term_Term_bvarsBelow KK (CL_Semantics_sumBodyAV w Fss)
Proof
  rpt gen_tac >> Cases_on `w = 0` >>
  simp [CL_Semantics_sumBodyAV_zero, CL_Semantics_sumBodyAV_pos,
        CL_Semantics_sqSumBodyAV_below, CL_Semantics_sumBodyAVPos_below]
QED

(* Lean: ConLeche.Semantics.sumTyAV_below  Semantics_Tower_SumTower.lean:1975 *)
Theorem CL_Semantics_sumTyAV_below:
  !(w:num) (pps:CL_Term_Term list) (Fss:CL_Term_Term list list) (k:num).
    CL_Semantics_DomsBelow k pps ==>
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow (k + LENGTH pps) Fs) ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_sumTyAV w pps Fss)
Proof
  rw [CL_Semantics_sumTyAV_def] >> irule CL_Semantics_mkLamsAV_below >>
  simp [CL_Semantics_sumBodyAV_below]
QED

(* Lean: ConLeche.Semantics.sumInjAtAV_below  Semantics_Tower_SumTower.lean:1984 *)
Theorem CL_Semantics_sumInjAtAV_below:
  !(w:num) (KK:num) (Fss:CL_Term_Term list list) (d:num) (tag:CL_Term_Term) (payload:CL_Term_Term).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    CL_Term_Term_bvarsBelow (KK + d) tag ==>
    CL_Term_Term_bvarsBelow (KK + d) payload ==>
    CL_Term_Term_bvarsBelow (KK + d) (CL_Semantics_sumInjAtAV w Fss d tag payload)
Proof
  simp [CL_Semantics_sumInjAtAV_def, CL_Term_Term_mkAppN_def,
        CL_Semantics_natAV_def, CL_Term_Term_bvarsBelow_def, GSYM ADD_ASSOC] >>
  rpt strip_tac >> irule CL_Semantics_caseAVAt_below >>
  simp [CL_Term_Term_bvarsBelow_def] >> metis_tac [CL_Semantics_towers_below]
QED

(* Lean: ConLeche.Semantics.mkTowerGoUPos_below  Semantics_Tower_SumTower.lean:1993 *)
Theorem CL_Semantics_mkTowerGoUPos_below:
  !(w:num) (E:CL_Term_Term) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k (Fs ++ [E]) ==>
    CL_Term_Term_bvarsBelow (k + LENGTH Fs) (CL_Semantics_mkTowerGoUPos w E Fs)
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Semantics_mkTowerGoUPos_def, CL_Term_Term_bvarsBelow_def,
        CL_Semantics_DomsBelow_def] >>
  rpt gen_tac >> strip_tac >>
  `k + SUC (LENGTH Fs) = k + (LENGTH Fs + 1)` by decide_tac >>
  `(k + 1) + LENGTH Fs = k + (LENGTH Fs + 1)` by decide_tac >>
  qpat_x_assum `!k. _` (qspec_then `k + 1` mp_tac) >>
  simp [CL_Semantics_VExprAux_bvarsBelow_liftN] >> strip_tac >>
  `k + (SUC (LENGTH Fs) + 1) = (k + 1) + (LENGTH Fs + 1)` by decide_tac >>
  pop_assum SUBST1_TAC >>
  irule CL_Semantics_VExprAux_bvarsBelow_liftN >>
  irule CL_Semantics_towerBodyAV_below >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Semantics.mkTowerGoU_below  Semantics_Tower_SumTower.lean:2022 *)
Theorem CL_Semantics_mkTowerGoU_below:
  !(w:num) (Fs:CL_Term_Term list) (E:CL_Term_Term) (k:num).
    CL_Semantics_DomsBelow k (Fs ++ [E]) ==>
    CL_Term_Term_bvarsBelow (k + LENGTH Fs) (CL_Semantics_mkTowerGoU w Fs E)
Proof
  rpt gen_tac >> Cases_on `w = 0` >>
  simp [CL_Semantics_mkTowerGoU_zero, CL_Semantics_mkTowerGoU_pos,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_mkTowerGoUPos_below]
QED

(* Lean: ConLeche.Semantics.uChains_below  Semantics_Tower_SumTower.lean:2030 *)
Theorem CL_Semantics_uChains_below:
  !(KK:num) (Fss:CL_Term_Term list list).
    (!(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_DomsBelow KK Fs) ==>
    (!(Fs':CL_Term_Term list). MEM Fs' (CL_Semantics_uChains Fss) ==> CL_Semantics_DomsBelow KK Fs')
Proof
  simp [CL_Semantics_uChains_def, MEM_MAP] >> rpt strip_tac >>
  gvs [] >> irule CL_Semantics_DomsBelow_append_idxEq >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sumMkAV_below  Semantics_Tower_SumTower.lean:2037 *)
Theorem CL_Semantics_sumMkAV_below:
  !(w:num) (j:num) (ds:CL_Term_Term list) (Fs:CL_Term_Term list) (Fss:CL_Term_Term list list) (k:num) (nP:num).
    CL_Semantics_DomsBelow k ds ==>
    CL_Semantics_DomsBelow (k + nP) Fs ==>
    (!(Fs':CL_Term_Term list). MEM Fs' Fss ==> CL_Semantics_DomsBelow (k + nP) Fs') ==>
    nP + LENGTH Fs = LENGTH ds ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_sumMkAV w j ds Fs Fss)
Proof
  rpt strip_tac >>
  `CL_Semantics_DomsBelow (k + nP) (Fs ++ [CL_Semantics_idxEqAV []])` by
    (irule CL_Semantics_DomsBelow_append_idxEq >> simp []) >>
  `CL_Term_Term_bvarsBelow ((k + nP) + LENGTH Fs)
     (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV []))` by
    (irule CL_Semantics_mkTowerGoU_below >> first_assum ACCEPT_TAC) >>
  `CL_Term_Term_bvarsBelow ((k + nP) + LENGTH Fs)
     (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
        (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))` by
    (irule CL_Semantics_sumInjAtAV_below >>
     (first_assum ACCEPT_TAC ORELSE simp [CL_Semantics_numeralAV_below])) >>
  `(k + nP) + LENGTH Fs = k + LENGTH ds` by decide_tac >>
  PURE_REWRITE_TAC [CL_Semantics_sumMkAV_def] >>
  irule CL_Semantics_mkLamsAV_below >> metis_tac []
QED
