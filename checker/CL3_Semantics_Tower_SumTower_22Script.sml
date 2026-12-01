Theory CL3_Semantics_Tower_SumTower_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Term_Const CLT_SetModel_Value CLT_SetModel_Ops CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted
  CLT_SetTheory_Derive_Sigma CLT_Term_Subst CL_SetModel_Ops_1 CLT_SetTheory_Core CL_Semantics_Kit_1
  CLT_SetModel_TupleTower CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Interp_1
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem sumTower_pos_graph[local]:
  !L w A B b. CL_SetTheory L ==> L.Mem b A ==>
    (!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univ L w)) ==>
    CL_SetModel_lamV L A B = CL_SetModel_lamR L (w + 1) A B /\
    L.Mem (CL_SetModel_lamR L (w + 1) A B) (CL_SetModel_psigmaFibreSpace L w A) /\
    CL_SetTheory_app L (CL_SetModel_lamR L (w + 1) A B) b = B b
Proof
  rpt strip_tac
  >- (irule CL_SetModel_lamV_eq_pos >> simp [] >> qexists_tac `b` >>
      metis_tac [CL_SetTheory_IsTy_ne_pt, CL_SetTheory_IsTy_of_mem_univ])
  >- (irule CL_SetModel_lamR_mem_psigmaFibreSpace >> metis_tac [])
  >> simp [CL_SetModel_app_lamR_pos]
QED

Theorem sumTower_pos_apps[local]:
  !L w A B b c. CL_SetTheory L ==>
    L.Mem A (CL_SetTheory_univ L w) ==>
    L.Mem B (CL_SetModel_psigmaFibreSpace L w A) ==>
    L.Mem b A ==>
    CL_SetTheory_IsTy L (CL_SetTheory_app L B b) ==>
    L.Mem c (CL_SetTheory_app L B b) ==>
    let f = CL_SetModel_psigmaMkV L w w in
    let f1 = CL_SetTheory_app L f A in
    let f2 = CL_SetTheory_app L f1 B in
    let f3 = CL_SetTheory_app L f2 b in
    CL_SetModel_AppliesTo L f A /\ CL_SetModel_AppliesTo L f1 B /\
    CL_SetModel_AppliesTo L f2 b /\ CL_SetModel_AppliesTo L f3 c
Proof
  rpt gen_tac >> ntac 6 disch_tac >> simp [] >>
  `L.Mem (CL_SetModel_psigmaMkV L w w)
     (CL_SetModel_piV L (CL_SetTheory_univ L w)
        (\A. CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L w A)
          (\B. CL_SetModel_piV L A
            (\b. CL_SetModel_piV L (CL_SetTheory_app L B b)
              (\c. CL_SetTheory_sigmaSet L w A (\x. CL_SetTheory_app L B x))))))`
    by simp [CL_Semantics_psigmaMkV_ww_mem] >>
  `CL_SetTheory_IsTy L (CL_SetTheory_univ L w) /\
   CL_SetTheory_IsTy L A /\ CL_SetTheory_IsTy L (CL_SetModel_psigmaFibreSpace L w A)`
    by (simp [CL_SetTheory_IsTy_univ, CL_SetModel_psigmaFibreSpace_def,
              CL_SetModel_IsTy_piV] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  qpat_x_assum `L.Mem (CL_SetModel_psigmaMkV L w w) _` (fn m0 =>
    qpat_x_assum `CL_SetTheory L` (fn hl =>
    qpat_x_assum `L.Mem A (CL_SetTheory_univ L w)` (fn ha =>
    qpat_x_assum `L.Mem B (CL_SetModel_psigmaFibreSpace L w A)` (fn hb =>
    qpat_x_assum `L.Mem b A` (fn hx =>
    qpat_x_assum `L.Mem c (CL_SetTheory_app L B b)` (fn hc =>
      let val app = MATCH_MP (SPEC_ALL CL_SetModel_app_mem_piV) hl
          val applies = MATCH_MP (SPEC_ALL CL_SetModel_appliesTo_of_mem_piV) hl
          fun step m a = CONV_RULE (DEPTH_CONV BETA_CONV) (MATCH_MP (MATCH_MP app m) a)
          val m1 = step m0 ha
          val m2 = step m1 hb
          val m3 = step m2 hx
          fun apply m arg ty = MATCH_MP (MATCH_MP (MATCH_MP applies m) ty) arg
      in first_assum (fn t0 =>
           first_assum (fn t1 =>
           first_assum (fn t2 =>
           first_assum (fn t3 =>
             ACCEPT_TAC (LIST_CONJ [apply m0 ha t0, apply m1 hb t1,
                                   apply m2 hx t2, apply m3 hc t3])))))
      end))))))
QED

Theorem sumTower_pos_constants[local]:
  (!L rho w. CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_psigmaMk [w;w]) =
             CL_SetModel_psigmaMkV L w w) /\
  (!L rho w. CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_punitUnit [w]) =
             CL_SetTheory_unitAt L w)
Proof
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem sumTower_pos_wd_atoms[local]:
  (!L rho c us. CL_Semantics_WellDenoted L rho (CL_Term_Term_const c us)) /\
  (!L rho i. CL_Semantics_WellDenoted L rho (CL_Term_Term_bvar i)) /\
  (!L rho. CL_Semantics_WellDenoted L rho CL_Term_Term_prf)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

Theorem sumTower_pos_body_mem[local]:
  !L w rho Fs. CL_SetTheory L ==> CL_Semantics_FieldsBound L w rho Fs ==>
     L.Mem (CL_Semantics_interp L rho (CL_Semantics_towerBodyAV w Fs))
       (CL_SetTheory_univ L w)
Proof
  rpt strip_tac >> simp [CL_Semantics_towerBodyAV_interp, CL_Semantics_towerSet_univ_teleOfFields]
QED

(* Lean: ConLeche.Semantics.mkTowerGoUPos_wellDenoted  Semantics_Tower_SumTower.lean:1525 *)
Theorem CL_Semantics_mkTowerGoUPos_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(E:CL_Term_Term) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
          CL_Semantics_FieldsOkB L w rhop (Fs ++ [E]) ==>
          CL_Semantics_SpineFit L rhop Fs bs ==>
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList bs rhop) E) ==>
          CL_Semantics_WellDenoted L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoUPos w E Fs)))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  Induct_on `Fs` >> rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  rpt strip_tac
  >- (
    fs [CL_Semantics_FieldsOkB_def] >>
    `CL_SetModel_lamV L (CL_Semantics_interp L rhop E)
        (\x. CL_SetTheory_unitSetAt L w) =
     CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop E)
        (\x. CL_SetTheory_unitSetAt L w) /\
     L.Mem (CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop E)
        (\x. CL_SetTheory_unitSetAt L w))
        (CL_SetModel_psigmaFibreSpace L w (CL_Semantics_interp L rhop E)) /\
     CL_SetTheory_app L (CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop E)
        (\x. CL_SetTheory_unitSetAt L w)) (CL_SetTheory_pt L) =
        CL_SetTheory_unitSetAt L w`
      by (qspecl_then [`L`,`w`,`CL_Semantics_interp L rhop E`,
                        `\x. CL_SetTheory_unitSetAt L w`,`CL_SetTheory_pt L`]
                       mp_tac sumTower_pos_graph >>
          simp [CL_SetTheory_unitSetAt_mem_univ]) >>
    `CL_Semantics_interp L rhop
       (CL_Term_Term_lam E (CL_Term_Term_const CL_Term_BConst_punit [w])) =
     CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop E)
        (\x. CL_SetTheory_unitSetAt L w)`
      by simp [CL_Semantics_interp_lam, CL_Semantics_interp_def,
               CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
               CL_Option_getD_def, oEL_def] >>
    simp [CL_Semantics_mkTowerGoUPos_def, CL_Semantics_WellDenoted_app,
          CL_Semantics_WellDenoted_lam, CL_Semantics_WellDenoted_def,
          CL_Semantics_interp_app, CL_Semantics_interp_prf, sumTower_pos_constants] >>
    `CL_SetTheory_IsTy L (CL_SetTheory_unitSetAt L w)`
      by metis_tac [CL_SetTheory_unitSetAt_mem_univ, CL_SetTheory_IsTy_of_mem_univ] >>
    qspecl_then [`L`,`w`,`CL_Semantics_interp L rhop E`,
                 `CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop E)
                    (\x. CL_SetTheory_unitSetAt L w)`,
                 `CL_SetTheory_pt L`,`CL_SetTheory_unitAt L w`] mp_tac sumTower_pos_apps >>
    simp [CL_SetTheory_unitAt_mem_unitSetAt] >> metis_tac []
  ) >>
  rename1 `CL_Semantics_WellDenoted L (CL_Semantics_consList bs (CL_Semantics_cons b rhop))
         (CL_Semantics_mkTowerGoUPos w E (FF::Fs))` >>
  `CL_Semantics_FieldsBound L w rhop (FF::(Fs ++ [E]))`
    by (irule CL_Semantics_FieldsOkB_toBound >> simp []) >>
  fs [CL_Semantics_FieldsOkB_def, CL_Semantics_FieldsBound_def] >>
  `LENGTH bs = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH Fs + 1) 0
       (CL_Semantics_consList bs (CL_Semantics_cons b rhop)) = rhop`
    by (qspecl_then [`bs`,`1`,`CL_Semantics_cons b rhop`]
                     mp_tac CL_Semantics_shiftE_consList_add >>
        simp [Q.SPECL [`b`,`0`,`rhop`] CL_Semantics_shiftE_succ_cons
                |> SIMP_RULE (srw_ss()) [CL_Semantics_shiftE_zero_zero]]) >>
  `CL_Semantics_consList bs (CL_Semantics_cons b rhop) (LENGTH Fs) = b`
    by (mp_tac (Q.SPECL [`bs`,`CL_Semantics_cons b rhop`,`0`]
                         CL_Semantics_consList_apply_add) >>
        fs [CL_Semantics_cons_def]) >>
  PURE_ONCE_REWRITE_TAC [CL_Semantics_mkTowerGoUPos_def] >>
  qabbrev_tac `rho1 = CL_Semantics_consList bs (CL_Semantics_cons b rhop)` >>
  qabbrev_tac `AT = CL_Term_Term_liftN (LENGTH Fs + 1) FF 0` >>
  qabbrev_tac `BT = CL_Term_Term_liftN (LENGTH Fs + 1)
                       (CL_Semantics_towerBodyAV w (Fs ++ [E])) 1` >>
  qabbrev_tac `BV = \x. CL_Semantics_interp L (CL_Semantics_cons x rhop)
                         (CL_Semantics_towerBodyAV w (Fs ++ [E]))` >>
  `CL_Semantics_interp L rho1 AT = CL_Semantics_interp L rhop FF /\
   CL_Semantics_WellDenoted L rho1 AT`
    by (unabbrev_all_tac >> simp [CL_Semantics_interp_liftN, CL_Semantics_WellDenoted_liftN]) >>
  `!x. CL_Semantics_shiftE (LENGTH Fs + 1) 1 (CL_Semantics_cons x rho1) =
       CL_Semantics_cons x rhop`
    by (simp [GSYM (SIMP_RULE (srw_ss()) [] (Q.SPECL [`x`,`n`,`0`,`rho`] CL_Semantics_cons_shiftE))]) >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x rho1) BT = BV x`
    by (rpt gen_tac >> qunabbrev_tac `BT` >> qunabbrev_tac `BV` >>
        simp [CL_Semantics_interp_liftN]) >>
  `!x. L.Mem x (CL_Semantics_interp L rhop FF) ==>
       L.Mem (BV x) (CL_SetTheory_univ L w)`
    by (rpt strip_tac >> qunabbrev_tac `BV` >>
        qspecl_then [`L`,`w`,`CL_Semantics_cons x rhop`,`Fs ++ [E]`]
                     mp_tac sumTower_pos_body_mem >> simp []) >>
  `CL_SetModel_lamV L (CL_Semantics_interp L rhop FF) BV =
     CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop FF) BV /\
   L.Mem (CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop FF) BV)
     (CL_SetModel_psigmaFibreSpace L w (CL_Semantics_interp L rhop FF)) /\
   CL_SetTheory_app L (CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop FF) BV) b = BV b`
    by (qspecl_then [`L`,`w`,`CL_Semantics_interp L rhop FF`,`BV`,`b`]
                     mp_tac sumTower_pos_graph >> simp []) >>
  `CL_Semantics_interp L rho1 (CL_Term_Term_lam AT BT) =
   CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop FF) BV`
    by simp [CL_Semantics_interp_lam, ETA_AX] >>
  `CL_Semantics_WellDenoted L rho1 (CL_Term_Term_lam AT BT)`
    by (simp [CL_Semantics_WellDenoted_lam] >> rpt strip_tac >> qunabbrev_tac `BT` >>
        simp [CL_Semantics_WellDenoted_liftN] >>
        irule CL_Semantics_towerBodyAV_wellDenoted >> simp []) >>
  `CL_SetTheory_IsTy L (BV b)` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `CL_Semantics_WellDenoted L rho1 (CL_Semantics_mkTowerGoUPos w E Fs)`
    by (qunabbrev_tac `rho1` >> first_x_assum irule >> simp []) >>
  `CL_Semantics_SpineFit L (CL_Semantics_cons b rhop) (Fs ++ [E])
     (bs ++ [CL_SetTheory_pt L])`
    by (qunabbrev_tac `rho1` >>
        qpat_x_assum `CL_SetTheory L` (fn h =>
          qspecl_then [`Fs`,`bs`,`[E]`,`[CL_SetTheory_pt L]`,`CL_Semantics_cons b rhop`]
            mp_tac (MATCH_MP (Q.SPEC `L` CL_Semantics_SpineFit_append) h)) >>
        simp [CL_Semantics_SpineFit_def]) >>
  `L.Mem (CL_Semantics_interp L rho1 (CL_Semantics_mkTowerGoUPos w E Fs)) (BV b)`
    by (qunabbrev_tac `rho1` >> qunabbrev_tac `BV` >>
        `CL_Semantics_FieldsBound L w (CL_Semantics_cons b rhop) (Fs ++ [E])` by simp [] >>
        qpat_x_assum `CL_SetTheory L` (fn h => assume_tac h >>
          qpat_x_assum `w <> 0` (fn hw => assume_tac hw >>
            qspecl_then [`Fs ++ [E]`,`CL_Semantics_cons b rhop`,`bs ++ [CL_SetTheory_pt L]`]
              mp_tac (MATCH_MP (Q.SPEC `w` (MATCH_MP
                (Q.SPEC `L` CL_Semantics_mkTower_mem_teleOfFields) h)) hw))) >>
        simp [CL_Semantics_mkTowerGoUPos_interp, CL_Semantics_towerBodyAV_interp]) >>
  (* Keep the induction result and the abstraction's interpretation folded. *)
  simp [CL_Semantics_WellDenoted_app, sumTower_pos_wd_atoms,
        CL_Semantics_interp_app, CL_Semantics_interp_bvar, sumTower_pos_constants] >>
  qspecl_then [`L`,`w`,`CL_Semantics_interp L rhop FF`,
               `CL_SetModel_lamR L (w + 1) (CL_Semantics_interp L rhop FF) BV`, `b`,
               `CL_Semantics_interp L rho1 (CL_Semantics_mkTowerGoUPos w E Fs)`]
    mp_tac sumTower_pos_apps >> simp [] >> metis_tac []
QED
