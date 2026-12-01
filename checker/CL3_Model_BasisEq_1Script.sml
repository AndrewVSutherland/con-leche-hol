Theory CL3_Model_BasisEq_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CLT_Verify_EnvPreds CLT_Kernel_Env CL_Verify_Denote_1 CLT_Kernel_Expr CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CLT_Verify_Level CLT_Verify_Denote CLT_Kernel_ExprOps CL_SetModel_Ops_3
  CL_SetTheory_Derive_Univ_1 CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_2 CLT_SetModel_Ops
  CLT_Kernel_Basis_Eq CLT_Kernel_Basis_Builder CLT_Kernel_Level CL3_Semantics_EqTower_1 CL3_Model_EqTower_1 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19
  CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23
  CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25 CL3_Model_BasisQuot_26 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Level_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqSpine  Model_BasisEq.lean:60 *)
Definition CL_Model_eqSpine_def:
  (CL_Model_eqSpine : (CL_Name -> num) -> num -> num -> num -> CL_Term_Term) (psi:CL_Name -> num) (i:num)
    (j:num)
    (k:num) =
    CL_Term_Term_app
      (CL_Term_Term_app (CL_Term_Term_app (CL_Semantics_eqValT psi) (CL_Term_Term_bvar i))
         (CL_Term_Term_bvar j))
      (CL_Term_Term_bvar k)
End

(* Lean: ConLeche.Model.eqReflSpine  Model_BasisEq.lean:64 *)
Definition CL_Model_eqReflSpine_def:
  (CL_Model_eqReflSpine : (CL_Name -> num) -> num -> num -> CL_Term_Term) (psi:CL_Name -> num) (i:num)
    (j:num) =
    CL_Term_Term_app (CL_Term_Term_app (CL_Semantics_eqReflValT psi) (CL_Term_Term_bvar i))
      (CL_Term_Term_bvar j)
End

(* Lean: ConLeche.Model.eqSpine_interp  Model_BasisEq.lean:68 *)
Theorem CL_Model_eqSpine_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (i:num) (j:num) (k:num) (rho:num -> 'V) (Aset:'V) (a:'V) (b:'V).
       rho i = Aset ==>
       rho j = a ==>
       rho k = b ==>
       L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a Aset ==>
       L.Mem b Aset ==>
       CL_Semantics_interp L rho (CL_Model_eqSpine psi i j k) = CL_SetTheory_eqv L a b /\
       CL_Semantics_WellDenoted L rho (CL_Model_eqSpine psi i j k) /\
       L.Mem (CL_Semantics_interp L rho (CL_Model_eqSpine psi i j k)) (CL_SetTheory_univZero L))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Model_eqSpine_def] >> conj_tac
  >- (simp [CL_Semantics_interp_def] >>
      irule CL_Model_eqValT_app3 >> simp []) >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`psi`, `rho`, `CL_Term_Term_bvar i`,
      `CL_Term_Term_bvar j`, `CL_Term_Term_bvar k`]
      (MATCH_MP CL_Model_eqValT_app3_okP h))) >>
  simp [CL_Semantics_WellDenoted_def, CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.eqReflSpine_data  Model_BasisEq.lean:88 *)
Theorem CL_Model_eqReflSpine_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (i:num) (j:num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Model_eqReflSpine psi i j) = CL_SetTheory_pt L /\
       CL_Semantics_WellDenoted L rho (CL_Model_eqReflSpine psi i j))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`rho`,
      `CL_Term_Term_app (CL_Semantics_eqReflValT psi) (CL_Term_Term_bvar i)`,
      `CL_Term_Term_bvar j`] (MATCH_MP CL_Model_WellDenoted_app_pt h)) >>
    mp_tac (Q.SPECL [`rho`, `CL_Semantics_eqReflValT psi`, `CL_Term_Term_bvar i`]
      (MATCH_MP CL_Model_WellDenoted_app_pt h)) >>
    assume_tac (Q.SPECL [`psi`, `rho`] (MATCH_MP CL_Model_eqReflValT_interp h)) >>
    assume_tac (Q.SPECL [`psi`, `rho`] (MATCH_MP CL_Model_eqReflValT_wellDenoted h))) >>
  `!n. CL_Semantics_WellDenoted L rho (CL_Term_Term_bvar n)` by
    simp [CL_Semantics_WellDenoted_def] >>
  simp [CL_Model_eqReflSpine_def] >> metis_tac []
QED

Theorem basis_eq_params[local]:
  (CL_ConstantInfo_toConstantVal CL_eqI).levelParams = [CL_uN]
Proof
  simp [CL_eqI_def, CL_eqA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

(* Lean: ConLeche.Model.denote_eqPinLeaf  Model_BasisEq.lean:99 *)
Theorem CL_Model_denote_eqPinLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (c0:CL_ConstantInfo) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_eqName) ==>
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_eqName [CL_Level_param CL_uN]) =
               SOME (m CL_eqName psi))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Level_substFn psi [CL_uN] [CL_Level_param CL_uN] = psi` by
    (mp_tac (Q.SPECL [`psi`,`[CL_uN]`] CL_Level_substFn_param_self) >> simp []) >>
  `CL_eqName <> CL_ConstantInfo_name c0` by metis_tac [] >>
  simp [Once CL_Verify_denote_def, basis_eq_params, CL_Verify_acvalWith_ne] >>
  fs [CL_Env_findQ_def, FIND_thm] >>
  simp [basis_eq_params, CL_Verify_acvalWith_ne]
QED

(* Lean: ConLeche.Model.eqTy  Model_BasisEq.lean:109 *)
Definition CL_Model_eqTy_def:
  (CL_Model_eqTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_sort 0)))
End

(* Lean: ConLeche.Model.eqReflTy  Model_BasisEq.lean:113 *)
Definition CL_Model_eqReflTy_def:
  (CL_Model_eqReflTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Model_eqSpine psi 1 0 0))
End

(* Lean: ConLeche.Model.denote_eqA_type  Model_BasisEq.lean:117 *)
Theorem CL_Model_denote_eqA_type:
  !(env':CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
    CL_Verify_denote acval env' psi 0 (CL_ConstantInfo_toConstantVal CL_eqI).type = SOME (CL_Model_eqTy psi)
Proof
  simp [CL_eqI_def, CL_eqA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_srt_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def,
        CL_BasisDSL_bv_def, CL_BasisDSL_prop_def, CL_uN_def,
        CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_fvar,
        CL_Expr_instantiate1_def, CL_Level_eval_def, CL_Model_eqTy_def]
QED

Theorem basis_eq_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  ONCE_REWRITE_TAC [numLib.num_CONV ``1:num``] >>
  REWRITE_TAC [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqTy_wellDenoted  Model_BasisEq.lean:125 *)
Theorem CL_Model_eqTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_WellDenotedTy L rho (CL_Model_eqTy psi))
Proof
  rw [CL_Model_WellDenotedTy_def, CL_Model_eqTy_def,
      CL_Semantics_WellDenoted_def, CL_Semantics_interp_def,
      CL_Semantics_cons_def, basis_eq_cons_one,
      CL_SetTheory_IsTy_univ, CL_SetModel_IsTy_piV] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.eqTy_interp  Model_BasisEq.lean:132 *)
Theorem CL_Model_eqTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Model_eqTy psi) =
         CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_uN))
           (\(a:'V). CL_SetModel_piV L a (\(x:'V). CL_SetModel_piV L a (\(x1:'V). CL_SetTheory_univZero L))))
Proof
  rw [CL_Model_eqTy_def, CL_Semantics_interp_def,
      CL_Semantics_cons_def, basis_eq_cons_one, CL_SetTheory_univ_zero]
QED

Theorem basis_eq_refl_expr[local]:
  (CL_ConstantInfo_toConstantVal CL_eqReflA).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
      (CL_Expr_forallE (CL_Expr_bvar 0)
        (CL_Expr_app (CL_Expr_app
          (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param CL_uN])
            (CL_Expr_bvar 1)) (CL_Expr_bvar 0)) (CL_Expr_bvar 0)))
Proof
  simp [CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_srt_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def,
        CL_BasisDSL_bv_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def, CL_uN_def]
QED

(* Lean: ConLeche.Model.denote_eqReflTy  Model_BasisEq.lean:145 *)
Theorem CL_Model_denote_eqReflTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_eqName) ==>
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          (!(psi1:CL_Name -> num). m CL_eqName psi1 = CL_Semantics_eqValT psi1) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
            <| consts := (c0 :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_eqReflA).type =
            SOME (CL_Model_eqReflTy psi)))
Proof
  rpt strip_tac >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
        <| consts := c0 :: env.consts; tables := env.tables |> psi d
        (CL_Expr_const CL_eqName [CL_Level_param CL_uN]) =
      SOME (CL_Semantics_eqValT psi)` by metis_tac [CL_Model_denote_eqPinLeaf] >>
  simp [basis_eq_refl_expr, CL_Verify_denote_forallE, CL_Verify_denote_sort,
        CL_Verify_denote_app, CL_Verify_denote_fvar, CL_Expr_instantiate1_def,
        CL_Level_eval_def, CL_Model_eqReflTy_def, CL_Model_eqSpine_def]
QED

Theorem basis_eq_atoms[local]:
  CL_Semantics_WellDenoted L rho (CL_Term_Term_bvar n) /\
  CL_Semantics_WellDenoted L rho (CL_Term_Term_sort u)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

Theorem basis_eq_pi_zero[local]:
  !L. CL_SetTheory L ==>
  !rho Aa B.
    CL_Semantics_WellDenoted L rho Aa /\
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) /\
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
      CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B /\
      L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) B)
        (CL_SetTheory_univZero L)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa B) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_pi Aa B)) (CL_SetTheory_univZero L)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    mp_tac (Q.SPECL [`rho`, `Aa`, `B`] (MATCH_MP CL_Model_WellDenoted_pi_zero h))) >>
  fs [metisLib.METIS_PROVE [] ``(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)``, FORALL_AND_THM]
QED

(* Lean: ConLeche.Model.eqReflTy_data  Model_BasisEq.lean:169 *)
Theorem CL_Model_eqReflTy_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Model_eqReflTy psi) /\
       CL_Semantics_interp L rho (CL_Model_eqReflTy psi) =
         CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_uN))
           (\(a:'V). CL_SetModel_piV L a (\(x:'V). CL_SetTheory_eqv L x x)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  `!Aset x. L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
      L.Mem x Aset ==>
      CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_cons Aset rho))
        (CL_Model_eqSpine psi 1 0 0) = CL_SetTheory_eqv L x x /\
      CL_Semantics_WellDenoted L (CL_Semantics_cons x (CL_Semantics_cons Aset rho))
        (CL_Model_eqSpine psi 1 0 0) /\
      L.Mem (CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_cons Aset rho))
        (CL_Model_eqSpine psi 1 0 0)) (CL_SetTheory_univZero L)` by
    (rpt gen_tac >> rpt disch_tac >>
     qpat_x_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`psi`, `1`, `0`, `0`,
         `CL_Semantics_cons x (CL_Semantics_cons Aset rho)`, `Aset`, `x`, `x`]
         (MATCH_MP CL_Model_eqSpine_interp h))) >>
     simp [CL_Semantics_cons_def, basis_eq_cons_one]) >>
  simp [CL_Model_eqReflTy_def] >> conj_tac
  >- (`!Aset. L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
        CL_Semantics_WellDenoted L (CL_Semantics_cons Aset rho)
          (CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Model_eqSpine psi 1 0 0)) /\
        L.Mem (CL_Semantics_interp L (CL_Semantics_cons Aset rho)
          (CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Model_eqSpine psi 1 0 0)))
          (CL_SetTheory_univZero L)` by
       (gen_tac >> disch_tac >>
        `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
        qpat_x_assum `CL_SetTheory L` (fn h =>
          match_mp_tac (MATCH_MP basis_eq_pi_zero h)) >>
        simp [CL_Semantics_interp_def, CL_Semantics_cons_def, basis_eq_atoms] >>
        gen_tac >> disch_tac >>
        qpat_x_assum `!a x. _ ==> _ ==> _` (qspecl_then [`Aset`, `x`] mp_tac) >>
        simp []) >>
      qpat_x_assum `CL_SetTheory L` (fn h =>
        assume_tac h >>
        mp_tac (Q.SPECL [`rho`, `CL_Term_Term_sort (psi CL_uN)`,
          `CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Model_eqSpine psi 1 0 0)`]
          (MATCH_MP basis_eq_pi_zero h))) >>
      fs [basis_eq_atoms, CL_SetTheory_IsTy_univ, CL_Semantics_interp_def, CL_Semantics_cons_def]) >>
  simp [CL_Semantics_interp_def, CL_Semantics_cons_def] >>
  irule CL_SetModel_piV_congr >> simp [] >> gen_tac >> disch_tac >>
  rename1 `L.Mem Aset (CL_SetTheory_univ L (psi CL_uN))` >>
  irule CL_SetModel_piV_congr >> simp [] >> gen_tac >> disch_tac >>
  rename1 `L.Mem x Aset` >>
  qpat_x_assum `!a x. _ ==> _ ==> _` (qspecl_then [`Aset`, `x`] mp_tac) >>
  simp []
QED
