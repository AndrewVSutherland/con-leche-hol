Theory CL3_Model_Inductives_BlockLeafOk_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CLT_Verify_Denote CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_BasisType_1
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ndTowerAV_below  Model_Inductives_BlockLeafOk.lean:32 *)
Theorem CL_Model_ndTowerAV_below:
  !(r:num) (b:num) (G:num -> CL_Term_Term) (n:num) (s:num) (d:num).
    (!(i:num). i < s + n ==> CL_Term_Term_bvarsBelow b (G i)) ==>
    CL_Term_Term_bvarsBelow (b + d) (CL_Semantics_ndTowerAV r G s d n)
Proof
  rpt gen_tac >> qid_spec_tac `d` >> qid_spec_tac `s` >> Induct_on `n`
  >- simp [CL_Semantics_ndTowerAV_def, CL_Term_Term_bvarsBelow_def]
  >> rpt gen_tac >> strip_tac
  >> `s < s + SUC n` by decide_tac
  >> `CL_Term_Term_bvarsBelow (b + d) (CL_Term_Term_liftN d (G s) 0)` by
       (irule CL_Semantics_VExprAux_bvarsBelow_liftN >> metis_tac [])
  >> `!i. i < s + 1 + n ==> CL_Term_Term_bvarsBelow b (G i)` by
       (rpt strip_tac >> first_x_assum irule >> decide_tac)
  >> `CL_Term_Term_bvarsBelow (b + (d + 1)) (CL_Semantics_ndTowerAV r G (s + 1) (d + 1) n)` by
       metis_tac []
  >> fs [CL_Semantics_ndTowerAV_def, CL_Term_Term_bvarsBelow_def, GSYM ADD_ASSOC]
QED

(* Lean: ConLeche.Model.ndMkTowerAV_below  Model_Inductives_BlockLeafOk.lean:51 *)
Theorem CL_Model_ndMkTowerAV_below:
  !(r:num) (b:num) (Gty:num -> CL_Term_Term) (G:num -> CL_Term_Term) (n:num) (s:num).
    (!(i:num). i < s + n ==> CL_Term_Term_bvarsBelow b (Gty i)) ==>
    (!(i:num). i < s + n ==> CL_Term_Term_bvarsBelow b (G i)) ==>
    CL_Term_Term_bvarsBelow b (CL_Semantics_ndMkTowerAV r Gty G s n)
Proof
  rpt gen_tac >> qid_spec_tac `s` >> Induct_on `n`
  >- simp [CL_Semantics_ndMkTowerAV_def, CL_Term_Term_bvarsBelow_def]
  >> rpt strip_tac
  >> `!i. i < s + 1 + n ==> CL_Term_Term_bvarsBelow b (Gty i)` by
       (rpt strip_tac >> qpat_x_assum `!i. i < s + SUC n ==> CL_Term_Term_bvarsBelow b (Gty i)` irule >> decide_tac)
  >> `!i. i < s + 1 + n ==> CL_Term_Term_bvarsBelow b (G i)` by
       (rpt strip_tac >> qpat_x_assum `!i. i < s + SUC n ==> CL_Term_Term_bvarsBelow b (G i)` irule >> decide_tac)
  >> `s < s + SUC n` by decide_tac
  >> `CL_Term_Term_bvarsBelow b (Gty s)` by metis_tac []
  >> `CL_Term_Term_bvarsBelow b (G s)` by metis_tac []
  >> `CL_Term_Term_bvarsBelow (b + 1) (CL_Semantics_ndTowerAV r Gty (s + 1) 1 n)` by
       (irule CL_Model_ndTowerAV_below >> first_assum ACCEPT_TAC)
  >> `CL_Term_Term_bvarsBelow b (CL_Semantics_ndMkTowerAV r Gty G (s + 1) n)` by
       (first_x_assum irule >> simp [])
  >> simp [CL_Semantics_ndMkTowerAV_def]
  >> irule CL_Semantics_VExprAux_bvarsBelow_mkAppN
  >> simp [CL_Term_Term_bvarsBelow_def] >> rpt strip_tac
  >> gvs [CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Model.famTyAV_below  Model_Inductives_BlockLeafOk.lean:86 *)
Theorem CL_Model_famTyAV_below:
  !(nP:num) (u:num) (w:num) (Ids:CL_Term_Term list).
    CL_Semantics_DomsBelow nP Ids ==> CL_Term_Term_bvarsBelow nP (CL_Semantics_famTyAV u w Ids)
Proof
  simp [CL_Semantics_famTyAV_def, CL_Semantics_idxTyAV_def,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_towerBodyAV_below]
QED

(* Lean: ConLeche.Model.blockArmAV_below  Model_Inductives_BlockLeafOk.lean:93 *)
Theorem CL_Model_blockArmAV_below:
  !(w:num) (nP:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (m:num).
    (!(c:num). CL_Semantics_DomsBelow nP (Idss c)) ==>
    (!(chain:CL_Term_Term list). MEM chain (Chs m) ==> CL_Semantics_DomsBelow (nP + 2) chain) ==>
    CL_Term_Term_bvarsBelow (nP + 1) (CL_Semantics_blockArmG w uf Idss Chs m)
Proof
  rpt strip_tac
  >> simp [CL_Semantics_blockArmG_def, CL_Semantics_idxTyAV_def, CL_Term_Term_bvarsBelow_def,
           ADD_ASSOC]
  >> conj_tac
  >- (irule CL_Semantics_VExprAux_bvarsBelow_liftN >> simp [CL_Semantics_towerBodyAV_below])
  >> irule CL_Semantics_sumBodyAV_below >> simp []
QED

(* Lean: ConLeche.Model.blockFunAV_below  Model_Inductives_BlockLeafOk.lean:106 *)
Theorem CL_Model_blockFunAV_below:
  !(k:num) (w:num) (nP:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
    (!(c:num). CL_Semantics_DomsBelow nP (Idss c)) ==>
    (!(m:num).
       m < k ==> (!(chain:CL_Term_Term list). MEM chain (Chs m) ==> CL_Semantics_DomsBelow (nP + 2) chain)) ==>
    CL_Term_Term_bvarsBelow nP (CL_Semantics_blockFunG k w uf Idss Chs)
Proof
  rpt strip_tac
  >> simp [CL_Semantics_blockFunG_def, CL_Term_Term_bvarsBelow_def]
  >> conj_tac
  >- (simp [CL_Semantics_famsTyBAV_def]
      >> mp_tac (Q.SPECL [`CL_Semantics_blockR k w uf`, `nP`, `\m. CL_Semantics_famTyAV (uf m) w (Idss m)`, `k`, `0`, `0`]
                   CL_Model_ndTowerAV_below)
      >> simp [CL_Model_famTyAV_below])
  >> irule CL_Model_ndMkTowerAV_below >> simp [] >> conj_tac
  >- (rpt strip_tac >> irule CL_Model_blockArmAV_below >> simp [] >> metis_tac [])
  >> rpt strip_tac >> irule CL_Semantics_VExprAux_bvarsBelow_liftN
  >> simp [CL_Model_famTyAV_below]
QED

(* Lean: ConLeche.Model.idxTupAV_below  Model_Inductives_BlockLeafOk.lean:125 *)
Theorem CL_Model_idxTupAV_below:
  !(k:num) (w:num) (nP:num) (uf:num -> num) (Idss:num -> CL_Term_Term list).
    (!(c:num). CL_Semantics_DomsBelow nP (Idss c)) ==>
    CL_Term_Term_bvarsBelow nP (CL_Semantics_idxTupAV k w uf Idss)
Proof
  rpt strip_tac >> simp [CL_Semantics_idxTupAV_def]
  >> irule CL_Model_ndMkTowerAV_below
  >> simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_idxTyAV_def, CL_Semantics_towerBodyAV_below]
QED

(* Lean: ConLeche.Model.blockBodyAV_below  Model_Inductives_BlockLeafOk.lean:134 *)
Theorem CL_Model_blockBodyAV_below:
  !(k:num) (w:num) (nP:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
    (!(c:num). CL_Semantics_DomsBelow nP (Idss c)) ==>
    (!(m:num).
       m < k ==> (!(chain:CL_Term_Term list). MEM chain (Chs m) ==> CL_Semantics_DomsBelow (nP + 2) chain)) ==>
    CL_Term_Term_bvarsBelow nP (CL_Semantics_blockBodyG k w uf Idss Chs)
Proof
  rpt strip_tac >> simp [CL_Semantics_blockBodyG_def]
  >> irule CL_Semantics_VExprAux_bvarsBelow_mkAppN
  >> simp [CL_Term_Term_bvarsBelow_def]
  >> rpt strip_tac >> gvs []
  >> FIRST [irule CL_Model_idxTupAV_below, irule CL_Model_blockFunAV_below]
  >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockTyAV_below  Model_Inductives_BlockLeafOk.lean:148 *)
Theorem CL_Model_blockTyAV_below:
  !(k:num) (w:num) (nP:num) (nIdx:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (m:num) (pps:CL_Term_Term list).
    CL_Semantics_DomsBelow 0 pps ==>
    LENGTH pps = nP + nIdx ==>
    LENGTH (Idss m) = nIdx ==>
    (!(c:num). CL_Semantics_DomsBelow nP (Idss c)) ==>
    (!(m1:num).
       m1 < k ==> (!(chain:CL_Term_Term list). MEM chain (Chs m1) ==> CL_Semantics_DomsBelow (nP + 2) chain)) ==>
    CL_Term_Term_bvarsBelow 0 (CL_Semantics_blockTyG k w uf Idss Chs pps m)
Proof
  rpt strip_tac
  >> qpat_x_assum `LENGTH (Idss m) = nIdx` (SUBST_ALL_TAC o SYM)
  >> simp [CL_Semantics_blockTyG_def]
  >> irule CL_Semantics_mkLamsAV_below
  >> simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_mkTowerGo_below]
  >> irule CL_Semantics_projNV_below
  >> irule CL_Semantics_VExprAux_bvarsBelow_liftN
  >> irule CL_Model_blockBodyAV_below >> simp [] >> metis_tac []
QED
