Theory CL3_Semantics_Tower_SumTower_20
Ancestors
  CLT_Term_Const CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1
  CLT_SetTheory_Derive_Sigma CLT_Term_Subst CLT_SetModel_Ops CL_SetModel_Ops_1 CLT_SetTheory_Core
  CL_Semantics_Kit_1 CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Interp_1 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem sumTower_sigma_intro_local:
  !(L:'V CL_SetTheory_ops) w A FF a b.
    CL_SetTheory L ==> w <> 0 ==>
    L.Mem A (CL_SetTheory_univ L w) ==>
    L.Mem a A ==>
    (!x. L.Mem x A ==> L.Mem (FF x) (CL_SetTheory_univ L w)) ==>
    L.Mem b (FF a) ==>
    CL_SetTheory_app L
      (CL_SetTheory_app L
        (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_psigmaMkV L w w) A)
          (CL_SetModel_lamV L A FF)) a) b = CL_SetTheory_spair L a b
Proof
  rpt strip_tac >>
  `FF a <> CL_SetTheory_pt L` by
    (irule CL_SetTheory_IsTy_ne_pt >> simp [] >>
     irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >> metis_tac []) >>
  `w + 1 <> 0` by decide_tac >>
  `CL_SetModel_lamV L A FF = CL_SetModel_lamR L (w + 1) A FF` by
    (qspecl_then [`(A:'V)`,`(FF:'V -> 'V)`,`(a:'V)`] mp_tac
       (UNDISCH (Q.SPEC `w + 1` (UNDISCH (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_SetModel_lamV_eq_pos)))) >> simp []) >>
  `L.Mem (CL_SetModel_lamR L (w + 1) A FF) (CL_SetModel_psigmaFibreSpace L w A)` by
    (qspecl_then [`w`,`(A:'V)`,`(a:'V)`,`(FF:'V -> 'V)`] mp_tac (UNDISCH (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_SetModel_lamR_mem_psigmaFibreSpace)) >> simp []) >>
  `CL_SetTheory_app L (CL_SetModel_lamR L (w + 1) A FF) a = FF a` by
    simp [CL_SetModel_app_lamR_pos] >>
  qspecl_then [`w`,`w`,`(A:'V)`,`CL_SetModel_lamR (L:'V CL_SetTheory_ops) (w + 1) A FF`,`(a:'V)`,`(b:'V)`]
    mp_tac (UNDISCH (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_SetModel_psigmaMkV_app)) >> simp [MAX_DEF]
QED

Theorem sumTower_cons_shiftE_local:
  !x n rho. CL_Semantics_shiftE n 1 (CL_Semantics_cons x rho) =
             CL_Semantics_cons x (CL_Semantics_shiftE n 0 rho)
Proof
  simp [GSYM (SIMP_RULE (srw_ss()) [] (Q.SPECL [`x`,`n`,`0`,`rho`] CL_Semantics_cons_shiftE))]
QED

(* Lean: ConLeche.Semantics.mkTowerGoUPos_interp  Semantics_Tower_SumTower.lean:1419 *)
Theorem CL_Semantics_mkTowerGoUPos_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(E:CL_Term_Term) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
          CL_Semantics_FieldsBound L w rhop (Fs ++ [E]) ==>
          CL_Semantics_SpineFit L rhop Fs bs ==>
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList bs rhop) E) ==>
          CL_Semantics_interp L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoUPos w E Fs) =
            CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L])))
Proof
  gen_tac >> strip_tac >> gen_tac >> strip_tac >> gen_tac >> Induct_on `Fs` >>
  rpt gen_tac >> Cases_on `bs` >>
  fs [CL_Semantics_SpineFit_def, CL_Semantics_FieldsBound_def, CL_Semantics_consList_def] >>
  rpt strip_tac
  >- (simp [CL_Semantics_mkTowerGoUPos_def, CL_Semantics_interp_def,
            CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
            CL_SetTheory_Tower_mkTower_def] >>
      qspecl_then [`L`,`w`,`CL_Semantics_interp L rhop E`,`\x. CL_SetTheory_unitSetAt L w`,
                   `CL_SetTheory_pt L`,`CL_SetTheory_unitAt L w`] mp_tac sumTower_sigma_intro_local >>
      simp [CL_SetTheory_unitSetAt_mem_univ, CL_SetTheory_unitAt_mem_unitSetAt] >> simp [CL_SetTheory_unitAt_pos]) >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons b rhop) Fs bs` >>
  `LENGTH bs = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH Fs + 1) 0 (CL_Semantics_consList bs (CL_Semantics_cons b rhop)) = rhop` by
    (qspecl_then [`b :: bs`,`rhop`] mp_tac CL_Semantics_shiftE_consList >>
     simp [CL_Semantics_consList_def, ADD1]) >>
  `CL_Semantics_consList bs (CL_Semantics_cons b rhop) (LENGTH Fs) = b` by
    (qspecl_then [`bs`,`CL_Semantics_cons b rhop`,`0`] mp_tac CL_Semantics_consList_apply_add >>
     simp [CL_Semantics_cons_def]) >>
  `CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_cons b rhop))
     (CL_Semantics_mkTowerGoUPos w E Fs) =
   CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L])` by metis_tac [] >>
  ONCE_REWRITE_TAC [CL_Semantics_mkTowerGoUPos_def] >>
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_def, CL_Semantics_interp_liftN, sumTower_cons_shiftE_local,
        CL_SetTheory_Tower_mkTower_def] >>
  irule sumTower_sigma_intro_local >> simp [] >> conj_tac
  >- (rpt strip_tac >>
      `CL_Semantics_FieldsBound L w (CL_Semantics_cons x rhop) (Fs ++ [E])` by metis_tac [] >>
      qspecl_then [`w`,`Fs ++ [E]`,`CL_Semantics_cons x (rhop:num -> 'V)`] mp_tac
        (UNDISCH (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_Semantics_towerBodyAV_interp)) >>
      impl_tac >- simp [] >> disch_then SUBST1_TAC >>
      irule CL_Semantics_towerSet_univ_teleOfFields >> simp []) >>
  `CL_Semantics_FieldsBound L w (CL_Semantics_cons b rhop) (Fs ++ [E])` by metis_tac [] >>
  `CL_Semantics_interp L (CL_Semantics_cons b rhop) (CL_Semantics_towerBodyAV w (Fs ++ [E])) =
   CL_SetTheory_Tower_towerSet L w (LENGTH (Fs ++ [E]))
      (CL_Semantics_teleOfFields L (CL_Semantics_cons b rhop) (Fs ++ [E]))` by
    (qspecl_then [`w`,`Fs ++ [E]`,`CL_Semantics_cons b (rhop:num -> 'V)`] mp_tac
        (UNDISCH (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_Semantics_towerBodyAV_interp)) >> simp []) >>
  asm_rewrite_tac [] >>
  irule CL_Semantics_mkTower_mem_teleOfFields >> simp [] >>
  irule CL_Semantics_SpineFit_append >> simp [CL_Semantics_SpineFit_def]
QED
