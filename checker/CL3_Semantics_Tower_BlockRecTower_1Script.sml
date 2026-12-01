Theory CL3_Semantics_Tower_BlockRecTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair CLT_Term_Const CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Derive_Pt CLT_SetModel_Value CL_SetModel_Ops_1 CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CLT_SetModel_Ops CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Empty_1
  CLT_Term_Syntax CLT_Term_Subst CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_SetTheory_Derive_Sigma CL_Semantics_Kit_1 CL_SetModel_Ops_2
  CL_SetTheory_Derive_Univ_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_TypeU
  CLT_Semantics_Tower_TowerKit CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_Semantics_BasisOk_1
  CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_Pt_1
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.pt_mem_dnegSpace_of  Semantics_Tower_BlockRecTower.lean:56 *)
Theorem CL_Semantics_pt_mem_dnegSpace_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V) (x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_pt L) (CL_SetModel_dnegSpace L A))
Proof
  rw [CL_SetModel_dnegSpace_def] >>
  `CL_SetModel_piR L 0 A (\_. CL_SetTheory_empty L) = CL_SetTheory_empty L` by
    (simp [CL_SetModel_piR_zero] >> irule CL_SetTheory_truthVal_eq_empty >>
     metis_tac [CL_SetTheory_not_mem_empty]) >>
  simp [CL_SetModel_pt_mem_piR_zero, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.Semantics.piR_zero_elim  Semantics_Tower_BlockRecTower.lean:65 *)
Theorem CL_Semantics_piR_zero_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V) (x:'V) (B:'V -> 'V).
       L.Mem f (CL_SetModel_piR L 0 A B) ==> L.Mem x A ==> (?(y:'V). L.Mem y (B x)))
Proof
  simp [CL_SetModel_piR_zero, CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.Semantics.andAV  Semantics_Tower_BlockRecTower.lean:73 *)
Definition CL_Semantics_andAV_def:
  (CL_Semantics_andAV : CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (P:CL_Term_Term) (Q:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_psigma [0; 0])
      [P; CL_Term_Term_lam P (CL_Term_Term_liftN 1 Q 0)]
End

(* Lean: ConLeche.Semantics.andChainAV  Semantics_Tower_BlockRecTower.lean:77 *)
Definition CL_Semantics_andChainAV_def:
  (CL_Semantics_andChainAV : CL_Term_Term list -> CL_Term_Term) [] =
    CL_Term_Term_const CL_Term_BConst_punit [0] /\
  (CL_Semantics_andChainAV : CL_Term_Term list -> CL_Term_Term) ((e:CL_Term_Term) :: (es:CL_Term_Term list)) =
    CL_Semantics_andAV e (CL_Semantics_andChainAV es)
End

Theorem block_shift_one[local]:
  !x rho. CL_Semantics_shiftE 1 0 (CL_Semantics_cons x rho) = rho
Proof
  rpt gen_tac >>
  qspecl_then [`x`,`0`,`rho`] mp_tac CL_Semantics_shiftE_succ_cons >>
  simp [CL_Semantics_shiftE_zero_zero]
QED

Theorem block_interp_psigma[local]:
  !L rho. CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_psigma [0;0]) =
          CL_SetModel_psigmaV L 0 0
Proof
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, GSYM ONE]
QED

Theorem block_interp_lift[local]:
  !L rho P Q. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_lam P (CL_Term_Term_liftN 1 Q 0)) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho P) (\x. CL_Semantics_interp L rho Q)
Proof
  simp [CL_Semantics_interp_lam, CL_Semantics_interp_liftN, block_shift_one]
QED

(* Lean: ConLeche.Semantics.interp_andAV  Semantics_Tower_BlockRecTower.lean:82 *)
Theorem CL_Semantics_interp_andAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(P:CL_Term_Term) (Q:CL_Term_Term) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho P) (CL_SetTheory_univZero L) ==>
       L.Mem (CL_Semantics_interp L rho Q) (CL_SetTheory_univZero L) ==>
       CL_Semantics_interp L rho (CL_Semantics_andAV P Q) =
         CL_SetTheory_sigmaSet L 0 (CL_Semantics_interp L rho P) (\(x:'V). CL_Semantics_interp L rho Q))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetModel_lamV L (CL_Semantics_interp L rho P) (\x. CL_Semantics_interp L rho Q))
         (CL_SetModel_psigmaFibreSpace L 0 (CL_Semantics_interp L rho P))` by
    (irule CL_SetModel_lamV_mem_psigmaFibreSpace >> simp [CL_SetTheory_univ_zero]) >>
  simp [CL_Semantics_andAV_def, CL_Term_Term_mkAppN_def, CL_Semantics_interp_app,
        block_interp_psigma, block_interp_lift, CL_SetModel_psigmaV_app, CL_SetTheory_univ_zero] >>
  irule CL_SetTheory_sigma_congr >> simp [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Semantics.andAV_univZero  Semantics_Tower_BlockRecTower.lean:95 *)
Theorem CL_Semantics_andAV_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(P:CL_Term_Term) (Q:CL_Term_Term) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho P) (CL_SetTheory_univZero L) ==>
       L.Mem (CL_Semantics_interp L rho Q) (CL_SetTheory_univZero L) ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_andAV P Q)) (CL_SetTheory_univZero L))
Proof
  simp [CL_Semantics_interp_andAV, CL_SetTheory_sigmaSet_def, CL_SetTheory_truthVal_mem_univZero]
QED

(* Lean: ConLeche.Semantics.pt_mem_andAV_iff  Semantics_Tower_BlockRecTower.lean:101 *)
Theorem CL_Semantics_pt_mem_andAV_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(P:CL_Term_Term) (Q:CL_Term_Term) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho P) (CL_SetTheory_univZero L) ==>
       L.Mem (CL_Semantics_interp L rho Q) (CL_SetTheory_univZero L) ==>
       (L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho (CL_Semantics_andAV P Q)) <=>
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho P) /\
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho Q)))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_interp_andAV, CL_SetTheory_sigmaSet_def, CL_SetTheory_mem_truthVal] >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED

(* Lean: ConLeche.Semantics.wd_andAV  Semantics_Tower_BlockRecTower.lean:113 *)
Theorem CL_Semantics_wd_andAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(P:CL_Term_Term) (Q:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho P ==>
       CL_Semantics_WellDenoted L rho Q ==>
       L.Mem (CL_Semantics_interp L rho P) (CL_SetTheory_univZero L) ==>
       L.Mem (CL_Semantics_interp L rho Q) (CL_SetTheory_univZero L) ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_andAV P Q))
Proof
  rpt strip_tac >>
  `L.Mem (CL_Semantics_interp L rho P) (CL_SetTheory_univ L 0)` by simp [CL_SetTheory_univ_zero] >>
  `L.Mem (CL_SetModel_psigmaV L 0 0)
       (CL_SetModel_piR L 1 (CL_SetTheory_univ L 0)
         (\A. CL_SetModel_piR L 1 (CL_SetModel_psigmaFibreSpace L 0 A) (\x. CL_SetTheory_univ L 0)))` by
    (drule CL_Semantics_psigmaV_rr_mem >> disch_then (qspec_then `0` mp_tac) >> simp []) >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_psigmaV L 0 0) (CL_Semantics_interp L rho P))
       (CL_SetModel_piR L 1 (CL_SetModel_psigmaFibreSpace L 0 (CL_Semantics_interp L rho P))
         (\x. CL_SetTheory_univ L 0))` by
    (drule_all (Q.SPECL [`L`,`1`,`CL_SetTheory_univ L 0`,`CL_SetModel_psigmaV L 0 0`,
       `CL_Semantics_interp L rho P`,
       `\A. CL_SetModel_piR L 1 (CL_SetModel_psigmaFibreSpace L 0 A) (\x. CL_SetTheory_univ L 0)`]
       CL_SetModel_app_mem_piR_pos |> SIMP_RULE (srw_ss()) []) >> simp []) >>
  `CL_SetTheory_IsTy L (CL_Semantics_interp L rho P)` by simp [CL_SetTheory_IsTy_def] >>
  simp [CL_Semantics_andAV_def, CL_Term_Term_mkAppN_def, CL_Semantics_WellDenoted_app,
        CL_Semantics_WellDenoted_const, CL_Semantics_WellDenoted_lam,
        CL_Semantics_WellDenoted_liftN, block_shift_one, block_interp_lift,
        CL_Semantics_interp_app, block_interp_psigma] >>
  conj_tac
  >- (irule (Q.SPECL [`L`,`1`,`CL_SetTheory_univ L 0`,`CL_SetModel_psigmaV L 0 0`,
        `CL_Semantics_interp L rho P`,
        `\A. CL_SetModel_piR L 1 (CL_SetModel_psigmaFibreSpace L 0 A) (\x. CL_SetTheory_univ L 0)`]
         CL_SetModel_appliesTo_of_mem_piR) >> simp [CL_SetTheory_IsTy_univ]) >>
  `CL_SetTheory_IsTy L (CL_SetModel_psigmaFibreSpace L 0 (CL_Semantics_interp L rho P))` by
    simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV] >>
  irule (Q.SPECL [`L`,`1`,`CL_SetModel_psigmaFibreSpace L 0 (CL_Semantics_interp L rho P)`,
      `CL_SetTheory_app L (CL_SetModel_psigmaV L 0 0) (CL_Semantics_interp L rho P)`,
      `CL_SetModel_lamV L (CL_Semantics_interp L rho P) (\x. CL_Semantics_interp L rho Q)`,
      `\x. CL_SetTheory_univ L 0`] CL_SetModel_appliesTo_of_mem_piR) >>
  simp [CL_SetModel_lamV_mem_psigmaFibreSpace, CL_SetTheory_univ_zero]
QED

(* Lean: ConLeche.Semantics.andChainAV_facts  Semantics_Tower_BlockRecTower.lean:136 *)
Theorem CL_Semantics_andChainAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (es:CL_Term_Term list).
       (!(e:CL_Term_Term).
          MEM e es ==>
          L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_univZero L) /\ CL_Semantics_WellDenoted L rho e) ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_andChainAV es)) (CL_SetTheory_univZero L) /\
       CL_Semantics_WellDenoted L rho (CL_Semantics_andChainAV es))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `es`
  >- (qspecl_then [`L`] mp_tac CL_SetTheory_unitSet_mem_univ >>
      simp [CL_Semantics_andChainAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
            CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_SetTheory_unitSetAt_def,
            CL_Semantics_WellDenoted_const] >>
      disch_then (qspec_then `0` mp_tac) >> simp [CL_SetTheory_univ_zero]) >>
  simp [CL_Semantics_andChainAV_def] >> rpt strip_tac >>
  `L.Mem (CL_Semantics_interp L rho h) (CL_SetTheory_univZero L) /\
   CL_Semantics_WellDenoted L rho h` by metis_tac [] >>
  `L.Mem (CL_Semantics_interp L rho (CL_Semantics_andChainAV es)) (CL_SetTheory_univZero L) /\
   CL_Semantics_WellDenoted L rho (CL_Semantics_andChainAV es)` by metis_tac [] >>
  simp [CL_Semantics_andAV_univZero, CL_Semantics_wd_andAV]
QED

(* Lean: ConLeche.Semantics.pt_mem_andChainAV_iff  Semantics_Tower_BlockRecTower.lean:147 *)
Theorem CL_Semantics_pt_mem_andChainAV_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (es:CL_Term_Term list).
       (!(e:CL_Term_Term).
          MEM e es ==>
          L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_univZero L) /\ CL_Semantics_WellDenoted L rho e) ==>
       (L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho (CL_Semantics_andChainAV es)) <=>
          (!(e:CL_Term_Term). MEM e es ==> L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho e))))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `es`
  >- simp [CL_Semantics_andChainAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
            CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_SetTheory_unitSetAt_def,
            CL_SetTheory_pt_mem_unitSet] >>
  simp [CL_Semantics_andChainAV_def] >> rpt strip_tac >>
  `!e. MEM e es ==> L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_univZero L) /\
      CL_Semantics_WellDenoted L rho e` by metis_tac [] >>
  `L.Mem (CL_Semantics_interp L rho h) (CL_SetTheory_univZero L)` by metis_tac [] >>
  `L.Mem (CL_Semantics_interp L rho (CL_Semantics_andChainAV es)) (CL_SetTheory_univZero L)` by
    (drule CL_Semantics_andChainAV_facts >> disch_then (qspecl_then [`rho`,`es`] mp_tac) >> simp []) >>
  simp [CL_Semantics_pt_mem_andAV_iff] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.mkPisAV_eqE_univZero  Semantics_Tower_BlockRecTower.lean:170 *)
Theorem CL_Semantics_mkPisAV_eqE_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ds:CL_Term_Term list) (l:CL_Term_Term) (r:CL_Term_Term) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r)))
         (CL_SetTheory_univZero L))
Proof
  gen_tac >> strip_tac >> Induct_on `ds` >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def, CL_SetTheory_eqv_mem_univZero] >>
  rpt gen_tac >>
  `CL_SetModel_piV L (CL_Semantics_interp L rho h)
       (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r))) =
   CL_SetModel_piR L 0 (CL_Semantics_interp L rho h)
       (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r)))` by
     (irule CL_SetModel_piV_eq_zero >> simp []) >>
  simp [CL_SetModel_piR_zero_mem_univZero]
QED

(* Lean: ConLeche.Semantics.pt_mem_mkPisAV_eqE_iff  Semantics_Tower_BlockRecTower.lean:181 *)
Theorem CL_Semantics_pt_mem_mkPisAV_eqE_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ds:CL_Term_Term list) (l:CL_Term_Term) (r:CL_Term_Term) (rho:num -> 'V).
       L.Mem (CL_SetTheory_pt L)
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r))) <=>
         (!(xs:'V list).
            CL_Semantics_SpineFit L rho ds xs ==>
            CL_Semantics_interp L (CL_Semantics_consList xs rho) l =
              CL_Semantics_interp L (CL_Semantics_consList xs rho) r))
Proof
  gen_tac >> strip_tac >> Induct_on `ds`
  >- (simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def, CL_SetTheory_eqv_def,
            CL_SetTheory_mem_truthVal] >>
      rpt gen_tac >> eq_tac >> strip_tac
      >- (gen_tac >> Cases_on `xs` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
      >- (first_x_assum (qspec_then `[]` mp_tac) >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])) >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >> rpt gen_tac >>
  `CL_SetModel_piV L (CL_Semantics_interp L rho h)
       (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r))) =
   CL_SetModel_piR L 0 (CL_Semantics_interp L rho h)
       (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r)))` by
     (irule CL_SetModel_piV_eq_zero >> simp [CL_Semantics_mkPisAV_eqE_univZero]) >>
  simp [CL_SetModel_piR_zero, CL_SetTheory_mem_truthVal] >>
  `!x. (?y. L.Mem y (CL_Semantics_interp L (CL_Semantics_cons x rho)
                  (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r)))) <=>
         L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_cons x rho)
                  (CL_Semantics_mkPisAV ds (CL_Term_Term_eqE l r)))` by
    (gen_tac >> eq_tac >> strip_tac >-
       metis_tac [CL_Semantics_mkPisAV_eqE_univZero, CL_SetTheory_eq_pt_of_mem_univZero] >>
     metis_tac []) >>
  simp [] >> eq_tac >> strip_tac
  >- (gen_tac >> Cases_on `xs` >> gvs [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >> metis_tac [])
  >- (rpt strip_tac >> first_x_assum (qspec_then `x::xs` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
QED

(* Lean: ConLeche.Semantics.sigAV  Semantics_Tower_BlockRecTower.lean:219 *)
Definition CL_Semantics_sigAV_def:
  (CL_Semantics_sigAV : num -> num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term) (s:num) (v:num)
    (TT:CL_Term_Term)
    (rest:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_psigma [s; v]) [TT; CL_Term_Term_lam TT rest]
End

(* Lean: ConLeche.Semantics.tailLv  Semantics_Tower_BlockRecTower.lean:223 *)
Definition CL_Semantics_tailLv_def:
  (CL_Semantics_tailLv : num -> CL_Term_Term list -> num) (s:num) [] = 0 /\
  (CL_Semantics_tailLv : num -> CL_Term_Term list -> num) (s:num) (_ :: _) = s
End

(* Lean: ConLeche.Semantics.max_tailLv  Semantics_Tower_BlockRecTower.lean:231 *)
Theorem CL_Semantics_max_tailLv:
  !(s:num) (Ts:CL_Term_Term list). MAX s (CL_Semantics_tailLv s Ts) = s
Proof
  Cases_on `Ts` >> simp [CL_Semantics_tailLv_def, MAX_DEF]
QED

(* Lean: ConLeche.Semantics.sigChainAV  Semantics_Tower_BlockRecTower.lean:236 *)
Definition CL_Semantics_sigChainAV_def:
  (CL_Semantics_sigChainAV : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) (s:num) []
    (Q:CL_Term_Term) =
    Q /\
  (CL_Semantics_sigChainAV : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) (s:num)
    ((TT:CL_Term_Term) :: (Ts:CL_Term_Term list))
    (Q:CL_Term_Term) =
    CL_Semantics_sigAV s (CL_Semantics_tailLv s Ts) TT (CL_Semantics_sigChainAV s Ts Q)
End

(* Lean: ConLeche.Semantics.projChainAV  Semantics_Tower_BlockRecTower.lean:242 *)
Definition CL_Semantics_projChainAV_def:
  (CL_Semantics_projChainAV : num -> CL_Term_Term -> CL_Term_Term) 0 (e:CL_Term_Term) = CL_Term_Term_fst e /\
  (CL_Semantics_projChainAV : num -> CL_Term_Term -> CL_Term_Term) (SUC (i:num)) (e:CL_Term_Term) =
    CL_Semantics_projChainAV i (CL_Term_Term_snd e)
End

(* Lean: ConLeche.Semantics.selChainAV  Semantics_Tower_BlockRecTower.lean:247 *)
Definition CL_Semantics_selChainAV_def:
  (CL_Semantics_selChainAV : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) (s:num)
    (Ts:CL_Term_Term list)
    (Q:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_choice [s])
      [CL_Semantics_sigChainAV s Ts Q; CL_Term_Term_prf]
End

(* Lean: ConLeche.Semantics.sigChainV  Semantics_Tower_BlockRecTower.lean:251 *)
Definition CL_Semantics_sigChainV_def:
  (CL_Semantics_sigChainV : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term -> 'V)
    (L:'V CL_SetTheory_ops)
    (s:num)
    (rho:num -> 'V)
    []
    (Q:CL_Term_Term) =
    CL_Semantics_interp L rho Q /\
  (CL_Semantics_sigChainV : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term -> 'V)
    (L:'V CL_SetTheory_ops)
    (s:num)
    (rho:num -> 'V)
    ((TT:CL_Term_Term) :: (Ts:CL_Term_Term list))
    (Q:CL_Term_Term) =
    CL_SetTheory_sigmaSet L s (CL_Semantics_interp L rho TT)
      (\(r:'V). CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q)
End

(* Lean: ConLeche.Semantics.ssndN  Semantics_Tower_BlockRecTower.lean:256 *)
Definition CL_Semantics_ssndN_def:
  (CL_Semantics_ssndN : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) 0 (x:'V) = x /\
  (CL_Semantics_ssndN : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) (SUC (i:num)) (x:'V) =
    CL_Semantics_ssndN L i (CL_SetTheory_ssnd L x)
End

(* Lean: ConLeche.Semantics.ChainOk  Semantics_Tower_BlockRecTower.lean:261 *)
Definition CL_Semantics_ChainOk_def:
  ((CL_Semantics_ChainOk : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (s:num)
     (rho:num -> 'V)
     []
     (Q:CL_Term_Term) <=>
     L.Mem (CL_Semantics_interp L rho Q) (CL_SetTheory_univZero L) /\ CL_Semantics_WellDenoted L rho Q) /\
  ((CL_Semantics_ChainOk : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (s:num)
     (rho:num -> 'V)
     ((TT:CL_Term_Term) :: (Ts:CL_Term_Term list))
     (Q:CL_Term_Term) <=>
     L.Mem (CL_Semantics_interp L rho TT) (CL_SetTheory_univ L s) /\
     CL_Semantics_WellDenoted L rho TT /\
     (!(r:'V).
        L.Mem r (CL_Semantics_interp L rho TT) ==> CL_Semantics_ChainOk L s (CL_Semantics_cons r rho) Ts Q))
End

(* Lean: ConLeche.Semantics.interp_projChainAV  Semantics_Tower_BlockRecTower.lean:269 *)
Theorem CL_Semantics_interp_projChainAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (i:num) (e:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Semantics_projChainAV i e) =
         CL_SetTheory_sfst L (CL_Semantics_ssndN L i (CL_Semantics_interp L rho e)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `i` >>
  simp [CL_Semantics_projChainAV_def, CL_Semantics_ssndN_def, CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.sigChainV_tail_univ  Semantics_Tower_BlockRecTower.lean:281 *)
Theorem CL_Semantics_sigChainV_tail_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       L.Mem (CL_Semantics_sigChainV L s rho Ts Q) (CL_SetTheory_univ L (CL_Semantics_tailLv s Ts)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  qid_spec_tac `rho` >> Induct_on `Ts`
  >- simp [CL_Semantics_tailLv_def, CL_Semantics_sigChainV_def,
           CL_Semantics_ChainOk_def, CL_SetTheory_univ_zero] >>
  simp [CL_Semantics_tailLv_def, CL_Semantics_sigChainV_def, CL_Semantics_ChainOk_def] >>
  rpt strip_tac >>
  drule CL_SetTheory_sigma_mem_univ >>
  disch_then (qspecl_then [`s`,`CL_Semantics_tailLv s Ts`,`CL_Semantics_interp L rho h`,
       `\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q`] mp_tac) >>
  simp [CL_Semantics_max_tailLv] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sigChainV_univ  Semantics_Tower_BlockRecTower.lean:294 *)
Theorem CL_Semantics_sigChainV_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       L.Mem (CL_Semantics_sigChainV L s rho Ts Q) (CL_SetTheory_univ L s))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `Ts`
  >- (simp [CL_Semantics_ChainOk_def, CL_Semantics_sigChainV_def] >> strip_tac >>
      `CL_SetTheory_Subset L (CL_SetTheory_univ L 0) (CL_SetTheory_univ L s)` by
        (irule CL_SetTheory_univ_mono >> simp []) >>
      fs [CL_SetTheory_Subset_def, CL_SetTheory_univ_zero] >> metis_tac []) >>
  drule CL_Semantics_sigChainV_tail_univ >>
  disch_then (qspecl_then [`s`,`rho`,`h::t`,`Q`] mp_tac) >> simp [CL_Semantics_tailLv_def]
QED
