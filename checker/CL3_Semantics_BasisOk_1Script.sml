Theory CL3_Semantics_BasisOk_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Omega CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetModel_Value CLT_SetTheory_Basic
  CLT_Term_Subst CLT_SetModel_Ops CL_Term_Subst_1 CL_SetModel_Ops_2 CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_Univ CLT_Term_Const CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Empty
  CL_SetModel_Ops_3 CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CL3_Semantics_BasisType_1 CL3_Term_Const_1 CL3_SetTheory_Derive_Univ_1
  CL3_SetTheory_Basic_1 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetTheory_Derive_Quot_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.bval_mem_nat  Semantics_BasisOk.lean:55 *)
Theorem CL_Semantics_bval_mem_nat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_nat us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_nat us)))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  drule CL_SetTheory_omega_mem_univ_succ >> disch_then (qspec_then `0` mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.bval_mem_natZero  Semantics_BasisOk.lean:61 *)
Theorem CL_Semantics_bval_mem_natZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_natZero us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_natZero us)))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_natTyAV_def, CL_SetTheory_natzero_mem]
QED

(* Lean: ConLeche.Semantics.bval_mem_natSucc  Semantics_BasisOk.lean:67 *)
Theorem CL_Semantics_bval_mem_natSucc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_natSucc us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_natSucc us)))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_arrowA_def, CL_Semantics_natTyAV_def,
        CL_Term_Term_lift_def, CL_Term_Term_liftN_def, CL_SetModel_natSuccV_memV]
QED

(* Lean: ConLeche.Semantics.natStepSpace_eq  Semantics_BasisOk.lean:74 *)
Theorem CL_Semantics_natStepSpace_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(M:'V).
       CL_SetModel_piV L (CL_SetTheory_omega L)
         (\(n:'V).
            CL_SetModel_piV L (CL_SetTheory_app L M n)
              (\(x:'V). CL_SetTheory_app L M (CL_SetTheory_app L (CL_SetModel_natSuccV L) n))) =
         CL_SetModel_natStepSpace L M)
Proof
  rpt strip_tac >> simp [CL_SetModel_natStepSpace_def] >>
  irule CL_SetModel_piV_congr >> simp [] >>
  metis_tac [CL_SetModel_natSuccV_app]
QED

val basis_cons_indices =
  CL_Semantics_cons_def ::
  map (fn i => SIMP_RULE (srw_ss()) []
                 (Q.INST [`i` |-> i] (SPEC_ALL (CONJUNCT2 CL_Semantics_cons_def))))
      [`0`, `1`, `2`];

(* Lean: ConLeche.Semantics.interp_type_natRec  Semantics_BasisOk.lean:82 *)
Theorem CL_Semantics_interp_type_natRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_natRec us) =
         CL_SetModel_piV L (CL_SetModel_natMotiveSpace L (CL_Term_lv us 0))
           (\(M:'V).
              CL_SetModel_piV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                (\(x:'V).
                   CL_SetModel_piV L (CL_SetModel_natStepSpace L M)
                     (\(x1:'V). CL_SetModel_piV L (CL_SetTheory_omega L) (\(n:'V). CL_SetTheory_app L M n)))))
Proof
  rpt strip_tac >>
  simp (basis_cons_indices @
       [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_arrowA_def, CL_Term_Term_lift_def,
        CL_Term_Term_liftN_def, CL_Semantics_natTyAV_def, CL_Semantics_natZeroAV_def,
        CL_Semantics_natSuccAV_def, CL_SetModel_natMotiveSpace_def,
        CL_Semantics_natStepSpace_eq])
QED

(* Lean: ConLeche.Semantics.bval_mem_natRec  Semantics_BasisOk.lean:95 *)
Theorem CL_Semantics_bval_mem_natRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_natRec us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_natRec us)))
Proof
  simp [CL_Semantics_interp_type_natRec, CL_SetModel_bval_def,
        CL_SetModel_natRecV_mem]
QED

(* Lean: ConLeche.Semantics.bval_mem_punit  Semantics_BasisOk.lean:102 *)
Theorem CL_Semantics_bval_mem_punit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_punit us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_punit us)))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_SetTheory_unitSetAt_mem_univ]
QED

(* Lean: ConLeche.Semantics.bval_mem_punitUnit  Semantics_BasisOk.lean:108 *)
Theorem CL_Semantics_bval_mem_punitUnit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_punitUnit us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_punitUnit us)))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_punitAV_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_SetTheory_unitAt_mem_unitSetAt]
QED

(* Lean: ConLeche.Semantics.bval_mem_empty  Semantics_BasisOk.lean:117 *)
Theorem CL_Semantics_bval_mem_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_empty us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_empty us)))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_SetTheory_empty_mem_univ]
QED

(* Lean: ConLeche.Semantics.bval_mem_emptyRec  Semantics_BasisOk.lean:123 *)
Theorem CL_Semantics_bval_mem_emptyRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_emptyRec us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec us)))
Proof
  rpt strip_tac >>
  simp (basis_cons_indices @
       [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_arrowA_def, CL_Term_Term_lift_def,
        CL_Term_Term_liftN_def, CL_Term_emptyT_def,
        CL_SetModel_emptyRecV_def, CL_SetModel_emptyMotiveSpace_def]) >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.Semantics.bval_mem_psigma  Semantics_BasisOk.lean:138 *)
Theorem CL_Semantics_bval_mem_psigma:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_psigma us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_psigma us)))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_arrowA_def, CL_Term_Term_lift_def,
        CL_Term_Term_liftN_def, CL_Semantics_cons_def] >>
  drule CL_SetModel_psigmaV_mem >> simp [CL_SetModel_psigmaFibreSpace_def]
QED

(* Lean: ConLeche.Semantics.IsTy_psigmaV_app  Semantics_BasisOk.lean:145 *)
Theorem CL_Semantics_IsTy_psigmaV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (B:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem B (CL_SetModel_psigmaFibreSpace L v A) ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_psigmaV L u v) A) B))
Proof
  rpt strip_tac >> simp [CL_SetModel_psigmaV_app] >>
  `L.Mem (CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x))
         (CL_SetTheory_univ L (MAX u v))`
    suffices_by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  irule CL_SetTheory_sigma_mem_univ >> simp [] >>
  metis_tac [CL_SetModel_psigmaFibre_apply]
QED

(* Lean: ConLeche.Semantics.bval_mem_psigmaMk  Semantics_BasisOk.lean:151 *)
Theorem CL_Semantics_bval_mem_psigmaMk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_psigmaMk us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_psigmaMk us)))
Proof
  rpt strip_tac >>
  simp (basis_cons_indices @
       [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_arrowA_def, CL_Term_Term_lift_def,
        CL_Term_Term_liftN_def, CL_Semantics_psigmaAV_def, CL_Term_Term_mkAppN_def,
        CL_SetModel_psigmaMkV_def, GSYM CL_SetModel_psigmaFibreSpace_def,
        CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  ntac 3 (irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  irule CL_SetModel_lamV_mem >>
  simp [GSYM CL_SetModel_psigmaFibreSpace_def, CL_Semantics_IsTy_psigmaV_app] >>
  rpt strip_tac >> simp [CL_SetModel_psigmaV_app] >>
  rename1 `L.Mem (if _ then _ else CL_SetTheory_spair L a b)
                 (CL_SetTheory_sigmaSet L _ A (\y. CL_SetTheory_app L B y))` >>
  IF_CASES_TAC >> simp []
  >- (drule CL_SetTheory_pt_mem_sigma >>
      disch_then (qspecl_then [`A`, `\y. CL_SetTheory_app L B y`, `a`, `b`] mp_tac) >> simp [])
  >> drule CL_SetTheory_spair_mem >>
  disch_then (qspecl_then [`MAX (CL_Term_lv us 0) (CL_Term_lv us 1)`,
                           `A`, `\y. CL_SetTheory_app L B y`, `a`, `b`] mp_tac) >>
  fs [CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Semantics.bval_mem_quot  Semantics_BasisOk.lean:174 *)
Theorem CL_Semantics_bval_mem_quot:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_quot us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_quot us)))
Proof
  rpt strip_tac >>
  simp (basis_cons_indices @
       [CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Semantics_relAV_def, CL_Term_Term_lift_def,
        CL_Term_Term_liftN_def, CL_SetModel_quotV_def, CL_SetModel_relSpace_def]) >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_quotSet_mem_univ, CL_SetTheory_IsTy_univ]
QED
