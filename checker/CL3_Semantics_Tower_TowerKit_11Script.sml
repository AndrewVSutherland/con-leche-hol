Theory CL3_Semantics_Tower_TowerKit_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_Value CL_Semantics_Interp_1 CLT_Term_Syntax CL_SetModel_Ops_3 CLT_SetTheory_Derive_Pt
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Term_Const CLT_Term_Subst
  CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Sigma CLT_SetModel_Ops CLT_SetTheory_Core CL_Semantics_Kit_1
  CLT_SetModel_TupleTower CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Interp_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGoPos_interp  Semantics_Tower_TowerKit.lean:966 *)
Theorem CL_Semantics_mkTowerGoPos_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
          CL_Semantics_FieldsBound L w rhop Fs ==>
          CL_Semantics_SpineFit L rhop Fs bs ==>
          CL_Semantics_interp L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoPos w Fs) =
            (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L bs)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  Induct_on `Fs` >> rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_FieldsBound_def, CL_Semantics_SpineFit_def,
        CL_Semantics_consList_def, CL_Semantics_mkTowerGoPos_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_SetTheory_unitAt_def,
        CL_SetTheory_Tower_mkTower_def] >>
  rpt strip_tac >>
  rename1 `L.Mem b (CL_Semantics_interp L rhop FF)` >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons b rhop) Fs bs` >>
  `LENGTH bs = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH Fs + 1) 0 (CL_Semantics_consList bs (CL_Semantics_cons b rhop)) = rhop` by
    (qpat_assum `LENGTH bs = LENGTH Fs` (fn th => REWRITE_TAC [GSYM th]) >>
     qspecl_then [`b::bs`, `rhop`] mp_tac CL_Semantics_shiftE_consList >>
     simp [CL_Semantics_consList_def, ADD1]) >>
  `CL_Semantics_consList bs (CL_Semantics_cons b rhop) (LENGTH Fs) = b` by
    (qpat_assum `LENGTH bs = LENGTH Fs` (fn th => REWRITE_TAC [GSYM th]) >>
     qspecl_then [`bs`, `CL_Semantics_cons b rhop`, `0`] mp_tac CL_Semantics_consList_apply_add >>
     simp [CL_Semantics_cons_def]) >>
  `CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_cons b rhop))
     (CL_Semantics_mkTowerGoPos w Fs) = CL_SetTheory_Tower_mkTower L bs` by
    (first_x_assum (qspecl_then [`CL_Semantics_cons b rhop`, `bs`] mp_tac) >> simp[]) >>
  `!x. L.Mem x (CL_Semantics_interp L rhop FF) ==>
       CL_Semantics_interp L (CL_Semantics_cons x rhop) (CL_Semantics_towerBodyAV w Fs) =
       CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L (CL_Semantics_cons x rhop) Fs)` by
    (rpt strip_tac >> irule CL_Semantics_towerBodyAV_interp >> simp[]) >>
  simp [CL_Semantics_interp_liftN, GSYM (SIMP_RULE (srw_ss()) [] (Q.SPECL [`x`, `n`, `0`, `rho`] CL_Semantics_cons_shiftE))] >>
  qabbrev_tac `AA = CL_Semantics_interp L rhop FF` >>
  qabbrev_tac `BB = (\x. CL_Semantics_interp L (CL_Semantics_cons x rhop) (CL_Semantics_towerBodyAV w Fs))` >>
  `L.Mem (CL_SetModel_lamV L AA BB) (CL_SetModel_psigmaFibreSpace L w AA)` by
    (simp [CL_SetModel_psigmaFibreSpace_def] >> irule CL_SetModel_lamV_mem >>
     simp [Abbr`AA`, Abbr`BB`, CL_SetTheory_IsTy_univ] >>
     metis_tac [CL_Semantics_towerSet_univ_teleOfFields]) >>
  `L.Mem (CL_SetTheory_Tower_mkTower L bs) (CL_SetTheory_app L (CL_SetModel_lamV L AA BB) b)` by
    (simp [CL_SetModel_app_lamV, Abbr`AA`, Abbr`BB`] >>
     irule CL_Semantics_mkTower_mem_teleOfFields >> simp[]) >>
  simp [CL_SetModel_psigmaMkV_app, MAX_IDEM]
QED

(* Lean: ConLeche.Semantics.mkTowerGo_interp  Semantics_Tower_TowerKit.lean:1044 *)
Theorem CL_Semantics_mkTowerGo_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
       (w <> 0 ==> CL_Semantics_FieldsBound L w rhop Fs) ==>
       CL_Semantics_SpineFit L rhop Fs bs ==>
       CL_Semantics_interp L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGo w Fs) =
         (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L bs))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  gvs [CL_Semantics_mkTowerGo_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
       CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_SetTheory_unitAt_def] >>
  drule_then (qspec_then `w` mp_tac) CL_Semantics_mkTowerGoPos_interp >>
  simp[] >> disch_then (qspecl_then [`Fs`, `rhop`, `bs`] mp_tac) >> simp[]
QED

(* Lean: ConLeche.Semantics.psigmaMkV_ww_mem  Semantics_Tower_TowerKit.lean:1056 *)
Theorem CL_Semantics_psigmaMkV_ww_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       L.Mem (CL_SetModel_psigmaMkV L w w)
         (CL_SetModel_piV L (CL_SetTheory_univ L w)
            (\(A:'V).
               CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L w A)
                 (\(B:'V).
                    CL_SetModel_piV L A
                      (\(a:'V).
                         CL_SetModel_piV L (CL_SetTheory_app L B a)
                           (\(x:'V). CL_SetTheory_sigmaSet L w A (\(x1:'V). CL_SetTheory_app L B x1)))))))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`w`, `w`] mp_tac) CL_SetModel_psigmaMkV_mem >>
  simp [MAX_IDEM]
QED
