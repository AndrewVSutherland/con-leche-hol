Theory CL3_Semantics_Tower_SumTower_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetModel_Value CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CL_SetTheory_Derive_Pt_2
  CLT_Semantics_WellDenoted CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Term_Subst CL_Semantics_Kit_1
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_Univ_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mem_idxEqAV  Semantics_Tower_SumTower.lean:958 *)
Theorem CL_Semantics_mem_idxEqAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V) (x:'V).
       L.Mem x (CL_Semantics_interp L rho (CL_Semantics_idxEqAV eqs)) ==>
       x = CL_SetTheory_pt L /\ CL_Semantics_EqAll L rho eqs)
Proof
  rw [CL_Semantics_idxEqAV_interp, CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.Semantics.EqsOk  Semantics_Tower_SumTower.lean:965 *)
Definition CL_Semantics_EqsOk_def:
  (CL_Semantics_EqsOk : 'V CL_SetTheory_ops -> (num -> 'V) -> (CL_Term_Term # CL_Term_Term) list -> bool)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (eqs:(CL_Term_Term # CL_Term_Term) list) <=>
    !(e:CL_Term_Term # CL_Term_Term).
      MEM e eqs ==> CL_Semantics_WellDenoted L rho (FST e) /\ CL_Semantics_WellDenoted L rho (SND e)
End

Theorem sumTower_shiftE_one_cons[local]:
  !x rho. CL_Semantics_shiftE 1 0 (CL_Semantics_cons x rho) = rho
Proof
  rpt gen_tac >>
  qspecl_then [`x`,`0`,`rho`] mp_tac CL_Semantics_shiftE_succ_cons >>
  simp [CL_Semantics_shiftE_zero_zero]
QED

(* Lean: ConLeche.Semantics.eqChainAV_wellDenoted  Semantics_Tower_SumTower.lean:969 *)
Theorem CL_Semantics_eqChainAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       CL_Semantics_EqsOk L rho eqs ==> CL_Semantics_WellDenoted L rho (CL_Semantics_eqChainAV eqs))
Proof
  gen_tac >> strip_tac >>
  Induct_on `eqs` >- simp [CL_Semantics_eqChainAV_def, CL_Semantics_WellDenoted_def] >>
  gen_tac >> PairCases_on `h` >>
  simp [CL_Semantics_eqChainAV_def, CL_Semantics_WellDenoted_pi,
        CL_Semantics_WellDenoted_eqE, CL_Semantics_interp_def,
        CL_SetTheory_IsTy_eqv, CL_Semantics_WellDenoted_liftN,
        CL_Semantics_interp_liftN, CL_Semantics_IsTy_eqChainAV,
        sumTower_shiftE_one_cons] >>
  gen_tac >> disch_tac >> conj_tac
  >- (qpat_x_assum `CL_Semantics_EqsOk _ _ _` mp_tac >>
      simp [CL_Semantics_EqsOk_def] >>
      disch_then (qspec_then `(h0,h1)` mp_tac) >> simp []) >>
  rpt strip_tac >>
  qpat_x_assum `!r. CL_Semantics_EqsOk _ r eqs ==> _` irule >>
  rw [CL_Semantics_EqsOk_def] >>
  rename1 `MEM p eqs` >>
  qpat_x_assum `CL_Semantics_EqsOk _ _ (_::eqs)` mp_tac >>
  simp [CL_Semantics_EqsOk_def] >>
  disch_then (qspec_then `p` mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.idxEqAV_wellDenoted  Semantics_Tower_SumTower.lean:982 *)
Theorem CL_Semantics_idxEqAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       CL_Semantics_EqsOk L rho eqs ==> CL_Semantics_WellDenoted L rho (CL_Semantics_idxEqAV eqs))
Proof
  rw [CL_Semantics_idxEqAV_def, CL_Semantics_negAV_def,
      CL_Semantics_WellDenoted_pi, CL_Semantics_eqChainAV_wellDenoted,
      CL_Semantics_IsTy_eqChainAV, CL_Semantics_WellDenoted_def,
      CL_Semantics_interp_def, CL_SetModel_bval_def, CL_SetTheory_IsTy_empty]
QED

(* Lean: ConLeche.Semantics.FieldsOkB_append_idxEq  Semantics_Tower_SumTower.lean:992 *)
Theorem CL_Semantics_FieldsOkB_append_idxEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (eqs:(CL_Term_Term # CL_Term_Term) list) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho Fs ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L rho Fs bs ==> CL_Semantics_EqsOk L (CL_Semantics_consList bs rho) eqs) ==>
       CL_Semantics_FieldsOkB L w rho (Fs ++ [CL_Semantics_idxEqAV eqs]))
Proof
  gen_tac >> strip_tac >> gen_tac >> gen_tac >>
  Induct_on `Fs`
  >- (rw [CL_Semantics_FieldsOkB_def, CL_Semantics_idxEqAV_mem_univ] >|
      [irule CL_Semantics_idxEqAV_wellDenoted >> simp [] >>
       first_x_assum (qspec_then `[]` mp_tac) >>
       simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def],
       irule CL_SetTheory_IsTy_of_mem_univ >>
       simp [] >> qexists_tac `0` >> simp [CL_Semantics_idxEqAV_mem_univ]]) >>
  rw [CL_Semantics_FieldsOkB_def] >>
  first_x_assum irule >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `!bs. CL_Semantics_SpineFit _ _ (_::_) bs ==> _`
    (qspec_then `a::bs` mp_tac) >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

Theorem sumTower_spineFit_idxEq_singleton[local]:
  !L. CL_SetTheory L ==> !rho eqs cs.
    (CL_Semantics_SpineFit L rho [CL_Semantics_idxEqAV eqs] cs <=>
      cs = [CL_SetTheory_pt L] /\ CL_Semantics_EqAll L rho eqs)
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `cs` >>
  simp [CL_Semantics_SpineFit_def] >> Cases_on `t` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_idxEqAV_interp,
        CL_SetTheory_mem_truthVal, CONJ_COMM]
QED

(* Lean: ConLeche.Semantics.spineFit_append_idxEq  Semantics_Tower_SumTower.lean:1009 *)
Theorem CL_Semantics_spineFit_append_idxEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho (Fs ++ [CL_Semantics_idxEqAV eqs]) ass <=>
         (?(bs:'V list).
            ass = bs ++ [CL_SetTheory_pt L] /\
            CL_Semantics_SpineFit L rho Fs bs /\
            CL_Semantics_EqAll L (CL_Semantics_consList bs rho) eqs))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> eq_tac >> strip_tac
  >- (drule_all CL_Semantics_spineFit_append_inv >> strip_tac >>
      gvs [sumTower_spineFit_idxEq_singleton] >> metis_tac []) >>
  gvs [] >> irule CL_Semantics_SpineFit_append >>
  simp [sumTower_spineFit_idxEq_singleton]
QED
