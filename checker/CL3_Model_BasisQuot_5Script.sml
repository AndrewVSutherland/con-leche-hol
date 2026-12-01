Theory CL3_Model_BasisQuot_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_SetModel_Value CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Quot CLT_SetTheory_Core
  CLT_Model_Currency CLT_SetTheory_Derive_TypeU CLT_SetModel_Ops CL_Semantics_Interp_1
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CL_Semantics_WellDenoted_1 CL_Verify_Denote_1
  CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_Basis_Names CLT_Model_Env_EnvModel CLT_Verify_EnvPreds CLT_Verify_Denote CLT_Model_Env_Laws
  CLT_Kernel_PropWhen CLT_Kernel_Basis_Builder CL_Model_Env_Laws_1 CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_SetModel_Tower CLT_Verify_Level CL_SetTheory_Derive_Graphs_1 CLT_Term_Const CL_SetTheory_Basic_1
  CL3_SetTheory_Derive_Quot_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_BasisRules_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_PropWhen_1 CL3_Term_Syntax_1
  CL3_Term_Syntax_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quot_cons_small[local]:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1 /\
  CL_Semantics_cons x rho 3 = rho 2
Proof
  EVAL_TAC
QED

(* Lean: ConLeche.Model.quotIndMotiveTy_wellDenoted  Model_BasisQuot.lean:591 *)
Theorem CL_Model_quotIndMotiveTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Aset:'V) (R:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_Model_WellDenotedTy L (CL_Semantics_cons R (CL_Semantics_cons Aset rho))
         (CL_Model_quotIndMotiveTy u))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [‘u’, ‘1’, ‘0’, ‘CL_Semantics_cons R (CL_Semantics_cons Aset rho)’,
    ‘Aset’, ‘R’] mp_tac) CL_Model_quotApp_data >>
  simp [quot_cons_small, CL_Semantics_cons_def] >> strip_tac >>
  simp [CL_Model_quotIndMotiveTy_def, CL_Model_WellDenotedTy_def,
    CL_Semantics_WellDenoted_def, CL_Semantics_interp_def, CL_SetModel_IsTy_piV,
    CL_SetTheory_IsTy_univ] >>
  irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >>
  qexists_tac ‘u’ >> simp [CL_SetTheory_quotSet_mem_univ]
QED

(* Lean: ConLeche.Model.quotIndMinorTy_wellDenoted  Model_BasisQuot.lean:599 *)
Theorem CL_Model_quotIndMinorTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Aset:'V) (R:'V) (M:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       L.Mem M (CL_Model_quotIndMotiveSpace L u Aset R) ==>
       CL_Model_WellDenotedTy L (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))
         (CL_Model_quotIndMinorTy u))
Proof
  rpt strip_tac >>
  ‘CL_SetTheory_IsTy L Aset’ by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  ‘CL_SetTheory_IsTy L (CL_SetTheory_quotSet L u Aset R)’ by
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_quotSet_mem_univ] >>
  ‘!a. L.Mem a Aset ==>
    CL_Semantics_WellDenoted L (CL_Semantics_cons a (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
      (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Model_quotMkApp u 3 2 0)) /\
    L.Mem (CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
      (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Model_quotMkApp u 3 2 0))) (CL_SetTheory_univ L 0)’ by
   (rpt gen_tac >> disch_tac >>
    drule_then (qspecl_then [‘u’, ‘3’, ‘2’, ‘0’,
      ‘CL_Semantics_cons a (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))’,
      ‘Aset’, ‘R’, ‘a’] mp_tac) CL_Model_quotMkApp_data >>
    simp [quot_cons_small, CL_Semantics_cons_def] >> strip_tac >>
    ‘L.Mem (CL_SetTheory_quotClass L u Aset R a) (CL_SetTheory_quotSet L u Aset R)’ by
      metis_tac [CL_SetTheory_quotClass_mem] >>
    fs [CL_Model_quotIndMotiveSpace_def] >>
    simp [CL_Semantics_WellDenoted_def, CL_Semantics_interp_def, quot_cons_small,
      CL_Semantics_cons_def] >>
    conj_tac >- metis_tac [CL_SetModel_appliesTo_of_mem_piV] >>
    qspecl_then [‘L’, ‘CL_SetTheory_quotSet L u Aset R’, ‘M’,
      ‘CL_SetTheory_quotClass L u Aset R a’, ‘\x. CL_SetTheory_univ L 0’]
      mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  fs [CL_Model_WellDenotedTy_def, CL_Model_quotIndMinorTy_def,
    CL_Semantics_WellDenoted_pi, CL_Semantics_WellDenoted_bvar,
    CL_Semantics_interp_def, quot_cons_small, CL_Semantics_cons_def,
    CL_SetModel_IsTy_piV] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.quotIndRa  Model_BasisQuot.lean:634 *)
Definition CL_Model_quotIndRa_def:
  (CL_Model_quotIndRa : num -> CL_Term_Term) (u:num) =
    CL_Term_Term_lam (CL_Term_Term_sort u)
      (CL_Term_Term_lam CL_Model_quotRelTy
         (CL_Term_Term_lam (CL_Model_quotIndMotiveTy u)
            (CL_Term_Term_lam (CL_Model_quotIndMinorTy u)
               (CL_Term_Term_lam (CL_Term_Term_bvar 3)
                  (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))))
End

Theorem quot_lam_pt[local]:
  CL_SetTheory L ==>
  CL_Model_WellDenotedTy L rho A ==>
  (!a. L.Mem a (CL_Semantics_interp L rho A) ==>
    CL_Semantics_WellDenoted L (CL_Semantics_cons a rho) b /\
    CL_Semantics_interp L (CL_Semantics_cons a rho) b = CL_SetTheory_pt L) ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) /\
  CL_Semantics_interp L rho (CL_Term_Term_lam A b) = CL_SetTheory_pt L
Proof
  rpt disch_tac >> irule CL_Model_WellDenoted_lam_zero_pt >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.quotIndRa_inner  Model_BasisQuot.lean:642 *)
Theorem CL_Model_quotIndRa_inner:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rho:num -> 'V) (Aset:'V) (R:'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons R (CL_Semantics_cons Aset rho))
         (CL_Term_Term_lam (CL_Model_quotIndMotiveTy u)
            (CL_Term_Term_lam (CL_Model_quotIndMinorTy u)
               (CL_Term_Term_lam (CL_Term_Term_bvar 3)
                  (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))) /\
       CL_Semantics_interp L (CL_Semantics_cons R (CL_Semantics_cons Aset rho))
         (CL_Term_Term_lam (CL_Model_quotIndMotiveTy u)
            (CL_Term_Term_lam (CL_Model_quotIndMinorTy u)
               (CL_Term_Term_lam (CL_Term_Term_bvar 3)
                  (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))) =
         CL_SetTheory_pt L)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  irule quot_lam_pt >> simp [CL_Model_quotIndMotiveTy_wellDenoted,
    CL_Model_quotIndMotiveTy_interp] >>
  qx_gen_tac ‘M’ >> disch_tac >>
  irule quot_lam_pt >> simp [CL_Model_quotIndMinorTy_wellDenoted,
    CL_Model_quotIndMinorTy_interp] >>
  qx_gen_tac ‘mk’ >> disch_tac >>
  ‘mk = CL_SetTheory_pt L’ by
   (fs [CL_Model_quotIndMinorSpace_def, CL_Model_quotIndMotiveSpace_def] >>
    irule CL_SetModel_eq_pt_of_mem_piV >> simp [] >>
    qexistsl_tac [‘Aset’, ‘\a. CL_SetTheory_app L M (CL_SetTheory_quotClass L u Aset R a)’] >>
    simp [GSYM CL_SetTheory_univ_zero] >> qx_gen_tac ‘a’ >> disch_tac >>
    ‘L.Mem (CL_SetTheory_quotClass L u Aset R a) (CL_SetTheory_quotSet L u Aset R)’ by
      metis_tac [CL_SetTheory_quotClass_mem] >>
    qspecl_then [‘L’, ‘CL_SetTheory_quotSet L u Aset R’, ‘M’,
      ‘CL_SetTheory_quotClass L u Aset R a’, ‘\x. CL_SetTheory_univ L 0’]
      mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  ‘CL_SetTheory_IsTy L Aset’ by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  irule quot_lam_pt >> simp [CL_Model_WellDenotedTy_def,
    CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar, quot_cons_small,
    CL_Semantics_cons_def] >>
  rpt gen_tac >> disch_tac >>
  irule CL_Model_WellDenoted_app_pt >>
  simp [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar,
    quot_cons_small, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.quotIndRa_facts  Model_BasisQuot.lean:687 *)
Theorem CL_Model_quotIndRa_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Model_quotIndRa u) /\
       CL_Semantics_interp L rho (CL_Model_quotIndRa u) = CL_SetTheory_pt L)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_Model_quotIndRa_def] >> irule quot_lam_pt >>
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_sort,
    CL_Semantics_interp_sort, CL_SetTheory_IsTy_univ] >>
  qx_gen_tac ‘Aset’ >> disch_tac >>
  ‘CL_SetTheory_IsTy L Aset’ by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  irule quot_lam_pt >>
  ‘CL_Model_WellDenotedTy L (CL_Semantics_cons Aset rho) CL_Model_quotRelTy’ by
    simp [CL_Model_WellDenotedTy_def, CL_Model_quotRelTy_interp,
      CL_Model_quotRelTy_wellDenoted, CL_Semantics_cons_def, CL_SetModel_relSpace_def,
      CL_SetModel_IsTy_piV] >>
  simp [CL_Model_quotRelTy_interp, CL_Model_quotIndRa_inner]
QED

(* Lean: ConLeche.Model.quotIndRa_interp  Model_BasisQuot.lean:711 *)
Theorem CL_Model_quotIndRa_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rho:num -> 'V). CL_Semantics_interp L rho (CL_Model_quotIndRa u) = CL_SetTheory_pt L)
Proof
  metis_tac [CL_Model_quotIndRa_facts]
QED

(* Lean: ConLeche.Model.quotIndRa_wellDenoted  Model_BasisQuot.lean:714 *)
Theorem CL_Model_quotIndRa_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(u:num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_quotIndRa u))
Proof
  metis_tac [CL_Model_quotIndRa_facts]
QED

(* Lean: ConLeche.Model.denote_quotInd_rhs  Model_BasisQuot.lean:717 *)
Theorem CL_Model_denote_quotInd_rhs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (x:CL_Name) (psi:CL_Name -> num).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA) A)
            <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_Semantics_quotIndRule).rhs =
            SOME (CL_Model_quotIndRa (psi CL_uN))))
Proof
  rpt strip_tac >>
  ‘CL_ConstantInfo_name CL_quotIndA <> CL_quotName /\
    CL_ConstantInfo_name CL_quotIndA <> CL_quotMkName’ by EVAL_TAC >>
  qpat_x_assum ‘CL_SetTheory L’ (fn th =>
    mp_tac (MATCH_MP CL_Model_denote_quotLeaf th) >>
    mp_tac (MATCH_MP CL_Model_denote_quotMkLeaf th)) >>
  disch_then (qspecl_then [‘env’, ‘m’] mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘A’,‘x’,‘CL_quotIndA’,‘psi’] assume_tac) >>
  disch_then (qspecl_then [‘env’, ‘m’] mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘A’,‘q’,‘CL_quotIndA’,‘psi’] assume_tac) >>
  gvs [] >>
  simp [CL_Semantics_quotIndRule_def, CL_Verify_denote_lam, CL_Verify_denote_forallE,
    CL_Verify_denote_sort, CL_Verify_denote_app, CL_Verify_denote_fvar,
    CL_Expr_instantiate1_def, CL_Level_eval_def, CL_Model_quotRelTy_def,
    CL_Model_quotApp_def, CL_Model_quotMkApp_def, CL_Model_quotIndMotiveTy_def,
    CL_Model_quotIndMinorTy_def, CL_Model_quotIndRa_def]
QED

Theorem quot_family_shape[local]:
  ?cv caps. CL_ConstantInfo_atLps CL_quotA [q] = CL_ConstantInfo_indInfo cv caps /\
    cv.levelParams = [q] /\
    CL_formerZ cv = CL_PropWhen_ifAllZero [q] /\
    CL_formerResSort cv.type <> NONE /\
    MEM cv.name CL_reservedBasisNames
Proof
  EVAL_TAC >> simp [CL_Expr_piResult_def, CL_Level_zeronessOf_def]
QED

Theorem quot_mk_head[local]:
  CL_Expr_getAppFn (CL_Expr_piResult
    (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type) =
  CL_Expr_const CL_quotName [CL_Level_param x]
Proof
  EVAL_TAC
QED

(* Lean: ConLeche.Model.quotMk_neverProp_ne_zero  Model_BasisQuot.lean:750 *)
Theorem CL_Model_quotMk_neverProp_ne_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(q:CL_Name) (x:CL_Name) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env).
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       (!(usj:CL_Level list) (phi:CL_Name -> num).
          CL_Model_FamNZ L acval env phi
            (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x]))
            usj ==>
          CL_Level_substFn phi [x] usj x <> 0))
Proof
  rpt strip_tac >>
  qspecl_then [‘q’] strip_assume_tac (GEN_ALL quot_family_shape) >>
  fs [CL_Model_FamNZ_def, CL_Model_ctorTypeFamily_def, quot_mk_head,
      CL_ctorFamily_def, CL_formerNeverZero_def] >>
  ‘~CL_PropWhen_holds phi (CL_Level_substPW [q] usj (CL_PropWhen_ifAllZero [q]))’ by
    (Cases_on ‘CL_Level_substPW [q] usj (CL_PropWhen_ifAllZero [q])’ >>
     gvs [CL_PropWhen_isNever_def, CL_PropWhen_holds_def]) >>
  fs [CL_Level_holds_substPW, CL_PropWhen_holds_def] >>
  Cases_on ‘usj’ >> gvs [CL_Model_substFn_one]
QED

(* Lean: ConLeche.Model.interp_quotMk_zero_spine  Model_BasisQuot.lean:793 *)
Theorem CL_Model_interp_quotMk_zero_spine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ys:CL_Term_Term list) (f:CL_Term_Term).
       CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ys) = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on ‘ys’ >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def, CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.quotRuleExtra_of  Model_BasisQuot.lean:802 *)
Theorem CL_Model_quotRuleExtra_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(q:CL_Name) (x:CL_Name) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env).
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       (!(acv:CL_Term_Term) (u:num) (usj:CL_Level list) (phi:CL_Name -> num).
          CL_Level_substFn phi [x] usj x = u ==>
          acv = CL_Term_Term_const CL_Term_BConst_quotMk [u] ==>
          (!(P:(num -> 'V) -> CL_Term_Term -> bool).
             (!(rho:num -> 'V) (a:CL_Term_Term).
                P rho a ==>
                (?(Aset:'V) (R:'V). L.Mem (CL_Semantics_interp L rho a) (CL_SetTheory_quotSet L u Aset R))) ==>
             (CL_Model_FamNZ L acval env phi
                (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x]))
                usj ==>
              (!(rho:num -> 'V) (a:CL_Term_Term).
                 P rho a ==> CL_Semantics_interp L rho a <> CL_SetTheory_pt L)) /\
             (!(rho:num -> 'V) (a:CL_Term_Term).
                P rho a ==>
                CL_Semantics_interp L rho a = CL_SetTheory_pt L ==>
                (!(ys:CL_Term_Term list).
                   CL_Semantics_interp L rho (CL_Term_Term_mkAppN acv ys) = CL_SetTheory_pt L)))))
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >> conj_tac
  >- (rpt strip_tac >>
      ‘u <> 0’ by metis_tac [CL_Model_quotMk_neverProp_ne_zero] >>
      metis_tac [CL_SetTheory_strict_quotSet, CL_SetTheory_Strict_def]) >>
  rpt strip_tac >>
  ‘u = 0’ by (CCONTR_TAC >> metis_tac [CL_SetTheory_strict_quotSet, CL_SetTheory_Strict_def]) >>
  irule CL_Model_interp_quotMk_zero_spine >> gvs [CL_Semantics_interp_def,
    CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
    CL_SetModel_quotMkV_def] >>
  irule CL_SetModel_lamV_eq_pt >> simp [] >> qx_gen_tac ‘AA’ >> disch_tac >>
  irule CL_SetModel_lamV_eq_pt >> simp [] >> qx_gen_tac ‘RR’ >> disch_tac >>
  irule CL_SetModel_lamV_eq_pt >> simp [] >> qx_gen_tac ‘aa’ >> disch_tac >>
  irule CL_SetTheory_mem_univ_zero >> simp [] >>
  qexists_tac ‘CL_SetTheory_quotSet L 0 AA RR’ >>
  simp [CL_SetTheory_quotSet_mem_univ, CL_SetTheory_quotClass_mem]
QED
