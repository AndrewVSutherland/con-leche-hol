Theory CL3_Model_EqTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Verify_EnvPreds CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_1
  CL_Semantics_Interp_1 CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CL3_Semantics_EqTower_1
  CL3_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_Model_Env_Laws_1 CLT_Kernel_Basis_Eq CLT_Kernel_Basis_Builder
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqValT_congr  Model_EqTower.lean:38 *)
Theorem CL_Model_eqValT_congr:
  !(psi1:CL_Name -> num) (psi2:CL_Name -> num).
    psi1 CL_uN = psi2 CL_uN ==> CL_Semantics_eqValT psi1 = CL_Semantics_eqValT psi2
Proof
  simp [CL_Semantics_eqValT_def]
QED

(* Lean: ConLeche.Model.eqReflValT_congr  Model_EqTower.lean:41 *)
Theorem CL_Model_eqReflValT_congr:
  !(psi1:CL_Name -> num) (psi2:CL_Name -> num).
    psi1 CL_uN = psi2 CL_uN ==> CL_Semantics_eqReflValT psi1 = CL_Semantics_eqReflValT psi2
Proof
  simp [CL_Semantics_eqReflValT_def]
QED

Theorem eqTower_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  REWRITE_TAC [arithmeticTheory.ONE, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqValT_interp  Model_EqTower.lean:46 *)
Theorem CL_Model_eqValT_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_eqValT psi) =
         CL_SetModel_lamV L (CL_SetTheory_univ L (psi CL_uN))
           (\(a:'V). CL_SetModel_lamV L a (\(x:'V). CL_SetModel_lamV L a (\(y:'V). CL_SetTheory_eqv L x y))))
Proof
  simp [CL_Semantics_eqValT_def, CL_Semantics_interp_def,
        CL_Semantics_cons_def, eqTower_cons_one]
QED

(* Lean: ConLeche.Model.eqValT_app₃  Model_EqTower.lean:54 *)
Theorem CL_Model_eqValT_app3:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (a:'V) (b:'V).
       L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a A ==>
       L.Mem b A ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (CL_Semantics_eqValT psi)) A) a)
         b =
         CL_SetTheory_eqv L a b)
Proof
  rpt strip_tac >>
  simp [CL_Model_eqValT_interp, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Model.eqValT_mem  Model_EqTower.lean:62 *)
Theorem CL_Model_eqValT_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_eqValT psi))
         (CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_uN))
            (\(a:'V).
               CL_SetModel_piV L a (\(x:'V). CL_SetModel_piV L a (\(x1:'V). CL_SetTheory_univZero L)))))
Proof
  rpt strip_tac >> simp [CL_Model_eqValT_interp] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >>
  simp [CL_SetTheory_eqv_mem_univZero, CL_SetTheory_IsTy_univZero]
QED

(* Lean: ConLeche.Model.eqValT_wellDenoted  Model_EqTower.lean:71 *)
Theorem CL_Model_eqValT_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_eqValT psi))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_eqValT_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_Semantics_cons_def, eqTower_cons_one,
        CL_SetTheory_IsTy_univ] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.eqReflValT_interp  Model_EqTower.lean:80 *)
Theorem CL_Model_eqReflValT_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_eqReflValT psi) = CL_SetTheory_pt L)
Proof
  rpt strip_tac >>
  simp [CL_Semantics_eqReflValT_def, CL_Semantics_interp_def, CL_Semantics_cons_def] >>
  irule CL_SetModel_lamV_eq_pt >> simp [] >>
  rpt strip_tac >> irule CL_SetModel_lamV_eq_pt >> simp []
QED

(* Lean: ConLeche.Model.eqReflValT_mem  Model_EqTower.lean:87 *)
Theorem CL_Model_eqReflValT_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_eqReflValT psi))
         (CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_uN))
            (\(a:'V). CL_SetModel_piV L a (\(x:'V). CL_SetTheory_eqv L x x))))
Proof
  rpt strip_tac >> simp [CL_Model_eqReflValT_interp] >>
  ‘!A:'V. CL_SetModel_piV L A (\x. CL_SetTheory_eqv L x x) =
          CL_SetModel_piR L 0 A (\x. CL_SetTheory_eqv L x x)’ by
    (gen_tac >> irule CL_SetModel_piV_eq_zero >> simp [CL_SetTheory_eqv_mem_univZero]) >>
  simp [] >>
  ‘!A:'V. CL_SetModel_piV L A
             (\a. CL_SetModel_piR L 0 a (\x. CL_SetTheory_eqv L x x)) =
          CL_SetModel_piR L 0 A
             (\a. CL_SetModel_piR L 0 a (\x. CL_SetTheory_eqv L x x))’ by
    (gen_tac >> irule CL_SetModel_piV_eq_zero >> simp [CL_SetModel_piR_zero_mem_univZero]) >>
  simp [] >> irule CL_SetModel_pt_mem_piR_zero_of >> simp [] >>
  rpt strip_tac >> irule CL_SetModel_pt_mem_piR_zero_of >> simp [CL_SetTheory_pt_mem_eqv_self]
QED

(* Lean: ConLeche.Model.eqReflValT_wellDenoted  Model_EqTower.lean:99 *)
Theorem CL_Model_eqReflValT_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_eqReflValT psi))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_eqReflValT_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_Semantics_cons_def, CL_SetTheory_IsTy_univ] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.eqValT_app₃_okP  Model_EqTower.lean:117 *)
Theorem CL_Model_eqValT_app3_okP:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
       CL_Semantics_WellDenoted L rho Aa ==>
       CL_Semantics_WellDenoted L rho la ==>
       CL_Semantics_WellDenoted L rho ra ==>
       L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho Aa) ==>
       L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho Aa) ==>
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Semantics_eqValT psi) Aa) la) ra) /\
       L.Mem
         (CL_Semantics_interp L rho
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Semantics_eqValT psi) Aa) la) ra))
         (CL_SetTheory_univZero L))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac ‘AA = CL_Semantics_interp L rho Aa’ >>
  qabbrev_tac ‘aa = CL_Semantics_interp L rho la’ >>
  qabbrev_tac ‘bb = CL_Semantics_interp L rho ra’ >>
  qabbrev_tac ‘ff = CL_Semantics_interp L rho (CL_Semantics_eqValT psi)’ >>
  ‘L.Mem ff (CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_uN))
     (\a. CL_SetModel_piV L a (\x. CL_SetModel_piV L a (\y. CL_SetTheory_univZero L))))’ by
    (qunabbrev_tac ‘ff’ >> simp [CL_Model_eqValT_mem]) >>
  ‘L.Mem (CL_SetTheory_app L ff AA)
     (CL_SetModel_piV L AA (\x. CL_SetModel_piV L AA (\y. CL_SetTheory_univZero L)))’ by
    (qspecl_then [‘L’, ‘CL_SetTheory_univ L (psi CL_uN)’, ‘ff’, ‘AA’,
       ‘\a. CL_SetModel_piV L a (\x. CL_SetModel_piV L a (\y. CL_SetTheory_univZero L))’]
       mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  ‘L.Mem (CL_SetTheory_app L (CL_SetTheory_app L ff AA) aa)
     (CL_SetModel_piV L AA (\y. CL_SetTheory_univZero L))’ by
    (qspecl_then [‘L’, ‘AA’, ‘CL_SetTheory_app L ff AA’, ‘aa’,
       ‘\x. CL_SetModel_piV L AA (\y. CL_SetTheory_univZero L)’]
       mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  ‘CL_SetTheory_IsTy L AA’ by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  ‘CL_SetTheory_IsTy L (CL_SetTheory_univ L (psi CL_uN))’ by simp [CL_SetTheory_IsTy_univ] >>
  unabbrev_all_tac >> conj_tac
  >- (simp [CL_Semantics_WellDenoted_def, CL_Semantics_interp_def, CL_Model_eqValT_wellDenoted] >>
      rpt conj_tac >> metis_tac [CL_SetModel_appliesTo_of_mem_piV]) >>
  simp [CL_Semantics_interp_def, CL_Model_eqValT_app3, CL_SetTheory_eqv_mem_univZero]
QED

(* Lean: ConLeche.Model.eqLaw_of_tower  Model_EqTower.lean:146 *)
Theorem CL_Model_eqLaw_of_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
       (!(psi:CL_Name -> num). m CL_eqName psi = CL_Semantics_eqValT psi) ==>
       CL_Model_EqLaw L env m)
Proof
  REWRITE_TAC [CL_Model_EqLaw_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  ‘ci = CL_eqI’ by metis_tac [optionTheory.SOME_11] >>
  ‘p = CL_uN’ by
    gvs [CL_eqI_def, CL_eqA_def, CL_ConstantInfo_toConstantVal_def,
         CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def] >>
  gvs [] >> conj_tac >> rpt (gen_tac ORELSE disch_tac)
  >- (irule CL_Model_eqValT_app3 >> simp []) >>
  irule CL_Model_eqValT_app3_okP >> simp []
QED
