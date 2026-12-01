Theory CL3_Semantics_Tower_SumTower_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Term_Const CLT_Prelude
  CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1
  CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
  CLT_SetModel_Ops CLT_SetModel_Value CLT_SetTheory_Derive_Omega CL_SetModel_Ops_2 CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Basic CL_SetModel_Ops_1 CLT_Semantics_Tower_TowerKit CLT_Term_Subst CL_Semantics_Interp_1
  CL_Semantics_Kit_1 CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Empty_1
  CL3_SetTheory_Derive_Univ_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TaggedSum_1 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_SetTheory_Basic_1 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sqSumBodyAV_wellDenoted  Semantics_Tower_SumTower.lean:738 *)
Theorem CL_Semantics_sqSumBodyAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L 0 rho Fss ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_sqSumBodyAV Fss))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_sqSumBodyAV_def, CL_Semantics_negAV_def,
        CL_Semantics_WellDenoted_pi, CL_Semantics_interp_def,
        CL_SetModel_IsTy_piV, CL_Semantics_natAV_def, CL_SetModel_bval_def,
        CL_SetTheory_IsTy_omega, CL_SetTheory_IsTy_empty,
        CL_Semantics_WellDenoted_def] >>
  rpt strip_tac >>
  imp_res_tac CL_Semantics_case_fibre >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Semantics.sumBodyAVPos_wellDenoted  Semantics_Tower_SumTower.lean:750 *)
Theorem CL_Semantics_sumBodyAVPos_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(rho:num -> 'V) (Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rho Fss ==>
          CL_Semantics_WellDenoted L rho (CL_Semantics_sumBodyAVPos w Fss)))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_sumBodyAVPos_def, CL_Semantics_WellDenoted_app,
        CL_Semantics_WellDenoted_lam, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def,
        CL_Semantics_natAV_def, CL_SetTheory_IsTy_omega] >>
  `L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L w)` by
    metis_tac [CL_Semantics_omega_mem_univ_pos] >>
  `L.Mem (CL_SetModel_psigmaV L w w)
      (CL_SetModel_piR L (w + 1) (CL_SetTheory_univ L w)
        (\A. CL_SetModel_piR L (w + 1) (CL_SetModel_psigmaFibreSpace L w A)
              (\x. CL_SetTheory_univ L w)))` by
    simp [CL_Semantics_psigmaV_rr_mem] >>
  rpt conj_tac
  >- (irule CL_SetModel_appliesTo_of_mem_piR >>
      metis_tac [CL_SetTheory_IsTy_univ])
  >- metis_tac [CL_Semantics_case_fibre]
  >- (irule CL_SetModel_appliesTo_of_mem_piR >> simp [] >>
      qexistsl_tac [`CL_SetModel_psigmaFibreSpace L w (CL_SetTheory_omega L)`,
                    `\x. CL_SetTheory_univ L w`, `w + 1`] >>
      CONJ_TAC
      >- simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV] >>
      conj_tac
      >- (qpat_assum `CL_SetTheory L` (fn h =>
            qspecl_then [`w`, `rho`, `Fss`] mp_tac
              (MATCH_MP CL_Semantics_sumFibreLam_eq h)) >>
          simp [CL_Semantics_interp_def, CL_Semantics_natAV_def, CL_SetModel_bval_def] >>
          disch_then SUBST1_TAC >>
          irule CL_SetModel_lamR_mem_psigmaFibreSpace >>
          metis_tac [CL_SetTheory_natzero_mem, CL_Semantics_case_fibre])
      >- (qspecl_then [`L`, `w + 1`, `CL_SetTheory_univ L w`,
                        `CL_SetModel_psigmaV L w w`, `CL_SetTheory_omega L`,
                        `\A. CL_SetModel_piR L (w + 1) (CL_SetModel_psigmaFibreSpace L w A)
                               (\x. CL_SetTheory_univ L w)`]
                         mp_tac CL_SetModel_app_mem_piR_pos >> simp []))
QED

(* Lean: ConLeche.Semantics.sumBodyAV_wellDenoted  Semantics_Tower_SumTower.lean:773 *)
Theorem CL_Semantics_sumBodyAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_sumBodyAV w Fss))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  gvs [CL_Semantics_sumBodyAV_zero, CL_Semantics_sumBodyAV_pos] >>
  metis_tac [CL_Semantics_sqSumBodyAV_wellDenoted,
             CL_Semantics_sumBodyAVPos_wellDenoted]
QED

(* Lean: ConLeche.Semantics.sumTyAV  Semantics_Tower_SumTower.lean:782 *)
Definition CL_Semantics_sumTyAV_def:
  (CL_Semantics_sumTyAV : num -> CL_Term_Term list -> CL_Term_Term list list -> CL_Term_Term) (w:num)
    (pps:CL_Term_Term list)
    (Fss:CL_Term_Term list list) =
    CL_Semantics_mkLamsAV pps (CL_Semantics_sumBodyAV w Fss)
End

(* Lean: ConLeche.Semantics.ParamsOkS  Semantics_Tower_SumTower.lean:788 *)
Definition CL_Semantics_ParamsOkS_def:
  ((CL_Semantics_ParamsOkS : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     (Fss:CL_Term_Term list list)
     [] <=>
     CL_Semantics_SumFieldsOkB L w rho Fss) /\
  ((CL_Semantics_ParamsOkS : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     (Fss:CL_Term_Term list list)
     ((d:CL_Term_Term) :: (pps:CL_Term_Term list)) <=>
     CL_Semantics_WellDenoted L rho d /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho d) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho d) ==>
        CL_Semantics_ParamsOkS L w (CL_Semantics_cons a rho) Fss pps))
End

(* Lean: ConLeche.Semantics.sumTyAV_mem  Semantics_Tower_SumTower.lean:797 *)
Theorem CL_Semantics_sumTyAV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fss:CL_Term_Term list list) (pps:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_ParamsOkS L w rho Fss pps ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_sumTyAV w pps Fss))
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV pps (CL_Term_Term_sort w))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `rho` >> Induct_on `pps`
  >- simp [CL_Semantics_sumTyAV_def, CL_Semantics_mkLamsAV_def,
           CL_Semantics_mkPisAV_def, CL_Semantics_interp_def,
           CL_Semantics_ParamsOkS_def, CL_Semantics_sumBodyAV_interp,
           CL_Semantics_sumSet_univ_of_okB] >>
  fs [CL_Semantics_sumTyAV_def, CL_Semantics_mkLamsAV_def,
      CL_Semantics_mkPisAV_def, CL_Semantics_interp_def,
      CL_Semantics_ParamsOkS_def] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >>
  simp [CL_Semantics_IsTy_mkPisAV_sort] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sumTyAV_wellDenoted  Semantics_Tower_SumTower.lean:814 *)
Theorem CL_Semantics_sumTyAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fss:CL_Term_Term list list) (pps:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_ParamsOkS L w rho Fss pps ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_sumTyAV w pps Fss))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `rho` >> Induct_on `pps` >>
  fs [CL_Semantics_sumTyAV_def, CL_Semantics_mkLamsAV_def,
      CL_Semantics_ParamsOkS_def, CL_Semantics_WellDenoted_lam] >>
  metis_tac [CL_Semantics_sumBodyAV_wellDenoted]
QED

(* Lean: ConLeche.Semantics.eqChainAV  Semantics_Tower_SumTower.lean:860 *)
Definition CL_Semantics_eqChainAV_def:
  (CL_Semantics_eqChainAV : (CL_Term_Term # CL_Term_Term) list -> CL_Term_Term) [] =
    CL_Term_Term_const CL_Term_BConst_empty [0] /\
  (CL_Semantics_eqChainAV : (CL_Term_Term # CL_Term_Term) list -> CL_Term_Term)
    (((a:CL_Term_Term), (b:CL_Term_Term)) :: (r:(CL_Term_Term # CL_Term_Term) list)) =
    CL_Term_Term_pi (CL_Term_Term_eqE a b) (CL_Term_Term_liftN 1 (CL_Semantics_eqChainAV r) 0)
End

(* Lean: ConLeche.Semantics.idxEqAV  Semantics_Tower_SumTower.lean:866 *)
Definition CL_Semantics_idxEqAV_def:
  (CL_Semantics_idxEqAV : (CL_Term_Term # CL_Term_Term) list -> CL_Term_Term)
    (eqs:(CL_Term_Term # CL_Term_Term) list) =
    CL_Semantics_negAV (CL_Semantics_eqChainAV eqs)
End

(* Lean: ConLeche.Semantics.EqAll  Semantics_Tower_SumTower.lean:869 *)
Definition CL_Semantics_EqAll_def:
  (CL_Semantics_EqAll : 'V CL_SetTheory_ops -> (num -> 'V) -> (CL_Term_Term # CL_Term_Term) list -> bool)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (eqs:(CL_Term_Term # CL_Term_Term) list) <=>
    !(e:CL_Term_Term # CL_Term_Term).
      MEM e eqs ==> CL_Semantics_interp L rho (FST e) = CL_Semantics_interp L rho (SND e)
End

(* Lean: ConLeche.Semantics.EqAll_nil  Semantics_Tower_SumTower.lean:873 *)
Theorem CL_Semantics_EqAll_nil:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(rho:num -> 'V). CL_Semantics_EqAll L rho [])
Proof
  simp [CL_Semantics_EqAll_def]
QED

(* Lean: ConLeche.Semantics.EqAll_cons  Semantics_Tower_SumTower.lean:875 *)
Theorem CL_Semantics_EqAll_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (a:CL_Term_Term) (b:CL_Term_Term) (r:(CL_Term_Term # CL_Term_Term) list).
       CL_Semantics_EqAll L rho ((a, b) :: r) <=>
         CL_Semantics_interp L rho a = CL_Semantics_interp L rho b /\ CL_Semantics_EqAll L rho r)
Proof
  simp [CL_Semantics_EqAll_def] >> metis_tac [FST, SND]
QED

(* Reading the lifted tail discards the equation binder. *)
Theorem eqChainAV_cons_interp[local]:
  !L rho a b r. CL_SetTheory L ==>
  CL_Semantics_interp L rho (CL_Semantics_eqChainAV ((a,b)::r)) =
    CL_SetModel_piV L
      (CL_SetTheory_eqv L (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho b))
      (\x. CL_Semantics_interp L rho (CL_Semantics_eqChainAV r))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_eqChainAV_def, CL_Semantics_interp_def,
        CL_Semantics_interp_liftN, SIMP_RULE (srw_ss()) [] (Q.SPEC `0` (Q.SPEC `x` CL_Semantics_shiftE_succ_cons)), CL_Semantics_shiftE_zero_zero]
QED

Theorem eqChainAV_cons_piR[local]:
  !L rho a b r. CL_SetTheory L ==>
  L.Mem (CL_Semantics_interp L rho (CL_Semantics_eqChainAV r)) (CL_SetTheory_univZero L) ==>
  CL_Semantics_interp L rho (CL_Semantics_eqChainAV ((a,b)::r)) =
    CL_SetModel_piR L 0
      (CL_SetTheory_eqv L (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho b))
      (\x. CL_Semantics_interp L rho (CL_Semantics_eqChainAV r))
Proof
  simp [eqChainAV_cons_interp, CL_SetModel_piV_eq_zero]
QED

(* Lean: ConLeche.Semantics.eqChainAV_univZero  Semantics_Tower_SumTower.lean:887 *)
Theorem CL_Semantics_eqChainAV_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_eqChainAV eqs)) (CL_SetTheory_univZero L))
Proof
  gen_tac >> strip_tac >> Induct_on `eqs`
  >- simp [CL_Semantics_eqChainAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
           GSYM CL_SetTheory_univ_zero, CL_SetTheory_empty_mem_univ] >>
  rpt gen_tac >> rename1 `CL_Semantics_eqChainAV (ab :: r)` >>
  PairCases_on `ab` >> simp [eqChainAV_cons_piR, CL_SetModel_piR_zero_mem_univZero]
QED

(* Lean: ConLeche.Semantics.eqChainAV_inhab  Semantics_Tower_SumTower.lean:900 *)
Theorem CL_Semantics_eqChainAV_inhab:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       (?(y:'V). L.Mem y (CL_Semantics_interp L rho (CL_Semantics_eqChainAV eqs))) <=>
         ~CL_Semantics_EqAll L rho eqs)
Proof
  gen_tac >> strip_tac >> Induct_on `eqs`
  >- simp [CL_Semantics_eqChainAV_def, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_SetTheory_not_mem_empty,
           CL_Semantics_EqAll_nil] >>
  rpt gen_tac >> rename1 `CL_Semantics_eqChainAV (ab :: r)` >>
  PairCases_on `ab` >> simp [eqChainAV_cons_piR, CL_Semantics_eqChainAV_univZero, CL_SetModel_piR_def,
        CL_Semantics_exists_mem_truthVal, CL_SetTheory_eqv_def,
        CL_SetTheory_mem_truthVal, CL_Semantics_EqAll_cons] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.IsTy_eqChainAV  Semantics_Tower_SumTower.lean:927 *)
Theorem CL_Semantics_IsTy_eqChainAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_eqChainAV eqs)))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `eqs`
  >- simp [CL_Semantics_eqChainAV_def, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_SetTheory_IsTy_empty] >>
  rpt gen_tac >> rename1 `CL_Semantics_eqChainAV (ab :: r)` >>
  PairCases_on `ab` >> simp [eqChainAV_cons_interp, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Semantics.idxEqAV_interp  Semantics_Tower_SumTower.lean:933 *)
Theorem CL_Semantics_idxEqAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_idxEqAV eqs) =
         CL_SetTheory_truthVal L (CL_Semantics_EqAll L rho eqs))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_idxEqAV_def, CL_Semantics_interp_negAV] >>
  AP_TERM_TAC >> metis_tac [CL_Semantics_eqChainAV_inhab]
QED

(* Lean: ConLeche.Semantics.truthVal_mem_univ  Semantics_Tower_SumTower.lean:943 *)
Theorem CL_Semantics_truthVal_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(p:bool) (w:num). L.Mem (CL_SetTheory_truthVal L p) (CL_SetTheory_univ L w))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_truthVal L p) (CL_SetTheory_univ L 0)` by
    simp [CL_SetTheory_univ_zero, CL_SetTheory_truthVal_mem_univZero] >>
  `CL_SetTheory_Subset L (CL_SetTheory_univ L 0) (CL_SetTheory_univ L w)` by
    simp [CL_SetTheory_univ_mono] >>
  qpat_x_assum `CL_SetTheory_Subset L _ _`
    (fn h => qspec_then `CL_SetTheory_truthVal L p` mp_tac
                 (REWRITE_RULE [CL_SetTheory_Subset_def] h)) >>
  simp []
QED

(* Lean: ConLeche.Semantics.idxEqAV_mem_univ  Semantics_Tower_SumTower.lean:947 *)
Theorem CL_Semantics_idxEqAV_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V) (w:num).
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_idxEqAV eqs)) (CL_SetTheory_univ L w))
Proof
  simp [CL_Semantics_idxEqAV_interp, CL_Semantics_truthVal_mem_univ]
QED

(* Lean: ConLeche.Semantics.pt_mem_idxEqAV  Semantics_Tower_SumTower.lean:951 *)
Theorem CL_Semantics_pt_mem_idxEqAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V).
       L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho (CL_Semantics_idxEqAV eqs)) <=>
         CL_Semantics_EqAll L rho eqs)
Proof
  simp [CL_Semantics_idxEqAV_interp, CL_SetTheory_mem_truthVal]
QED
