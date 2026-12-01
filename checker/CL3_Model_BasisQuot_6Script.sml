Theory CL3_Model_BasisQuot_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetModel_Value CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CLT_Term_Const CLT_Model_Env_Laws
  CLT_Term_Subst CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pair CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Derive_Quot_1
  CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem basis_quot_fit_step:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a::args) rest <=>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
  CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) args rest
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem basis_quot_fit_nil:
  CL_Model_TeleFitPA L rho TT [] rest <=> rest = TT
Proof
  simp [Once CL_Model_TeleFitPA_cases, EQ_SYM_EQ]
QED

val inst_pi = List.nth (CONJUNCTS CL_Term_Term_inst_def, 5);

Theorem basis_quot_cons_one:
  CL_Semantics_cons v rho 1 = rho 0
Proof
  ONCE_REWRITE_TAC [arithmeticTheory.ONE] >> REWRITE_TAC [CL_Semantics_cons_def]
QED

Theorem basis_quot_fit:
  CL_SetTheory L ==>
  ((?rest. CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u) [a;r;x] rest) <=>
   L.Mem (CL_Semantics_interp L rho a) (CL_SetTheory_univ L u) /\
   L.Mem (CL_Semantics_interp L rho r)
     (CL_SetModel_relSpace L (CL_Semantics_interp L rho a)) /\
   L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho a))
Proof
  strip_tac >>
  simp [CL_Model_quotMkTy_def, basis_quot_fit_step, inst_pi,
        basis_quot_fit_nil, CL_Semantics_interp_inst0,
        CL_Model_quotRelTy_interp, CL_Model_interp_inst_cons1,
        CL_Semantics_interp_def, GSYM arithmeticTheory.ADD1,
        basis_quot_cons_one, CL_Semantics_cons_def]
QED

Theorem basis_quot_mk_interp:
  CL_SetTheory L ==>
  L.Mem (CL_Semantics_interp L rho a) (CL_SetTheory_univ L u) ==>
  L.Mem (CL_Semantics_interp L rho r)
    (CL_SetModel_relSpace L (CL_Semantics_interp L rho a)) ==>
  L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho a) ==>
  CL_Semantics_interp L rho
    (CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_quotMk [u]) [a;r;x]) =
  CL_SetTheory_quotClass L u (CL_Semantics_interp L rho a)
    (CL_Semantics_interp L rho r) (CL_Semantics_interp L rho x)
Proof
  rpt strip_tac >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_Term_lv_def, CLT_PreludeTheory.CL_List_getD_def, listTheory.oEL_THM,
        CLT_PreludeTheory.CL_Option_getD_def, CL_SetModel_quotMkV_app]
QED

(* Lean: ConLeche.Model.quotRuleT_of  Model_BasisQuot.lean:832 *)
Theorem CL_Model_quotRuleT_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (u':num).
       u <> 0 ==>
       (!(acvJ:CL_Term_Term) (acvC:CL_Term_Term).
          acvJ = CL_Term_Term_const CL_Term_BConst_quotMk [u'] ==>
          acvC = CL_Term_Term_const CL_Term_BConst_quotMk [u] ==>
          (!(rho:num -> 'V) (x1:CL_Term_Term) (x2:CL_Term_Term) (y1:CL_Term_Term) (y2:CL_Term_Term) (y3:CL_Term_Term) (restC:CL_Term_Term).
             L.Mem (CL_Semantics_interp L rho x1) (CL_SetTheory_univ L u) ==>
             L.Mem (CL_Semantics_interp L rho x2) (CL_SetModel_relSpace L (CL_Semantics_interp L rho x1)) ==>
             CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u') [y1; y2; y3] restC ==>
             L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN acvJ [y1; y2; y3]))
               (CL_SetTheory_quotSet L u (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2)) ==>
             CL_Semantics_interp L rho (CL_Term_Term_mkAppN acvJ [y1; y2; y3]) <> CL_SetTheory_pt L ==>
             (?(restC':CL_Term_Term).
                CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u) [x1; x2; y3] restC' /\
                CL_Semantics_interp L rho (CL_Term_Term_mkAppN acvC [x1; x2; y3]) =
                  CL_Semantics_interp L rho (CL_Term_Term_mkAppN acvJ [y1; y2; y3])))))
Proof
  rpt strip_tac >> gvs [] >>
  sg `L.Mem (CL_Semantics_interp L rho y1) (CL_SetTheory_univ L u') /\
      L.Mem (CL_Semantics_interp L rho y2)
        (CL_SetModel_relSpace L (CL_Semantics_interp L rho y1)) /\
      L.Mem (CL_Semantics_interp L rho y3) (CL_Semantics_interp L rho y1)`
  >- (simp [GSYM basis_quot_fit] >> qexists_tac `restC` >> simp []) >>
  gvs [] >>
  sg `CL_Semantics_interp L rho
    (CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_quotMk [u']) [y1;y2;y3]) =
    CL_SetTheory_quotClass L u' (CL_Semantics_interp L rho y1)
      (CL_Semantics_interp L rho y2) (CL_Semantics_interp L rho y3)`
  >- (irule basis_quot_mk_interp >> simp []) >>
  fs [] >>
  sg `u' <> 0` >- (strip_tac >> gvs [CL_SetTheory_quotClass_def]) >>
  sg `L.Mem (CL_Semantics_interp L rho y3) (CL_Semantics_interp L rho x1) /\
   CL_SetTheory_quotClass L u' (CL_Semantics_interp L rho y1)
     (CL_Semantics_interp L rho y2) (CL_Semantics_interp L rho y3) =
   CL_SetTheory_quotClass L u (CL_Semantics_interp L rho x1)
     (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho y3)`
  >- (drule_then (qspecl_then [`u`, `u'`] mp_tac)
          CL_SetTheory_quotClass_of_mem_quotSet_pos >>
        simp [] >> disch_then (qspecl_then
          [`CL_Semantics_interp L rho x1`, `CL_Semantics_interp L rho x2`,
           `CL_Semantics_interp L rho y1`, `CL_Semantics_interp L rho y2`,
           `CL_Semantics_interp L rho y3`] mp_tac) >> simp []) >>
  simp [basis_quot_mk_interp, GSYM CONJ_ASSOC] >>
  metis_tac [basis_quot_fit]
QED
