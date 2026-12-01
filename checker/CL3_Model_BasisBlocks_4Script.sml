Theory CL3_Model_BasisBlocks_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Verify_EnvPreds CLT_SetTheory_Derive_Omega CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetModel_Value CL_Semantics_Interp_1 CL_SetModel_Ops_2
  CLT_SetTheory_Basic CLT_SetTheory_Derive_Graphs CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Basis_Nat CLT_Kernel_Level CLT_Model_Env_EnvModel
  CLT_Verify_Denote CLT_Verify_Level CLT_Semantics_WellDenoted CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_3 CLT_Term_Const CL_Semantics_WellDenoted_1 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_BasisRules_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Basic_1
  CL3_Semantics_Interp_1 CL3_Semantics_BasisType_1 CL3_Model_BasisTypeOk_1 CL3_Model_BasisBlocks_1
  CLT_Kernel_Basis_Builder CLT_Term_Subst CL_Term_Subst_1 CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bb4_cons_num:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1 /\
  CL_Semantics_cons x rho 3 = rho 2
Proof
  CONV_TAC (DEPTH_CONV numLib.num_CONV) >>
  REWRITE_TAC [CL_Semantics_cons_def] >> simp []
QED

(* Lean: ConLeche.Model.natMotiveTy  Model_BasisBlocks.lean:486 *)
Definition CL_Model_natMotiveTy_def:
  (CL_Model_natMotiveTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat []) (CL_Term_Term_sort (psi CL_uN))
End

(* Lean: ConLeche.Model.natStepTy  Model_BasisBlocks.lean:490 *)
Definition CL_Model_natStepTy_def:
  (CL_Model_natStepTy : CL_Term_Term) =
    CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
      (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))
         (CL_Term_Term_app (CL_Term_Term_bvar 3)
            (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc []) (CL_Term_Term_bvar 1))))
End

(* Lean: ConLeche.Model.natMotiveTy_interp  Model_BasisBlocks.lean:496 *)
Theorem CL_Model_natMotiveTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Model_natMotiveTy psi) = CL_SetModel_natMotiveSpace L (psi CL_uN))
Proof
  simp [CL_Model_natMotiveTy_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_SetModel_natMotiveSpace_def]
QED

(* Lean: ConLeche.Model.natStepTy_interp  Model_BasisBlocks.lean:501 *)
Theorem CL_Model_natStepTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (M:'V) (z:'V).
       CL_Semantics_interp L (CL_Semantics_cons z (CL_Semantics_cons M rho)) CL_Model_natStepTy =
         CL_SetModel_natStepSpace L M)
Proof
  rpt strip_tac >>
  simp [CL_Model_natStepTy_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_SetModel_natStepSpace_def, CL_Semantics_cons_def, bb4_cons_num] >>
  irule CL_SetModel_piV_congr >> rw [] >>
  simp [CL_SetModel_natSuccV_app]
QED

(* Lean: ConLeche.Model.natZeroRa  Model_BasisBlocks.lean:511 *)
Definition CL_Model_natZeroRa_def:
  (CL_Model_natZeroRa : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Model_natMotiveTy psi)
      (CL_Term_Term_lam
         (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
         (CL_Term_Term_lam CL_Model_natStepTy (CL_Term_Term_bvar 1)))
End

(* Lean: ConLeche.Model.natSuccRa  Model_BasisBlocks.lean:517 *)
Definition CL_Model_natSuccRa_def:
  (CL_Model_natSuccRa : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Model_natMotiveTy psi)
      (CL_Term_Term_lam
         (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
         (CL_Term_Term_lam CL_Model_natStepTy
            (CL_Term_Term_lam (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))
                  (CL_Term_Term_app
                     (CL_Term_Term_app
                        (CL_Term_Term_app
                           (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])
                              (CL_Term_Term_bvar 3))
                           (CL_Term_Term_bvar 2))
                        (CL_Term_Term_bvar 1))
                     (CL_Term_Term_bvar 0))))))
End

(* Lean: ConLeche.Model.denote_natRec_zeroRhs  Model_BasisBlocks.lean:528 *)
Theorem CL_Model_denote_natRec_zeroRhs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
            <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_Semantics_natRecZeroRule).rhs =
            SOME (CL_Model_natZeroRa psi)))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`env`, `m`] (UNDISCH (Q.SPEC `L` CL_Model_denote_natRec_leaves))) >>
  simp [] >> disch_then (qspecl_then [`A`, `psi`] mp_tac) >>
  simp [] >> strip_tac >>
  simp [CL_Semantics_natRecZeroRule_def, CL_Model_natZeroRa_def,
        CL_Model_natMotiveTy_def, CL_Model_natStepTy_def,
        CL_Verify_denote_lam, CL_Verify_denote_forallE, CL_Verify_denote_app,
        CL_Verify_denote_sort, CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.denote_natRec_succRhs  Model_BasisBlocks.lean:552 *)
Theorem CL_Model_denote_natRec_succRhs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          CL_Verify_denote
            (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
               (\(psi1:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_natRec [psi1 CL_uN]))
            <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_Semantics_natRecSuccRule).rhs =
            SOME (CL_Model_natSuccRa psi)))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`env`, `m`] (UNDISCH (Q.SPEC `L` CL_Model_denote_natRec_leaves))) >>
  simp [] >> disch_then (qspecl_then [`\psi1. CL_Term_Term_const CL_Term_BConst_natRec [psi1 CL_uN]`, `psi`] mp_tac) >>
  simp [] >> strip_tac >>
  `!d. CL_Verify_denote
        (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
          (\psi1. CL_Term_Term_const CL_Term_BConst_natRec [psi1 CL_uN]))
        <| consts := CL_natRecA :: env.consts; tables := env.tables |>
        psi d (CL_Expr_const (CL_Name_str CL_natName (CL_Str "rec")) [CL_Level_param CL_uN]) =
        SOME (CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])` by (
    `CL_ConstantInfo_name CL_natRecA = CL_Name_str CL_natName (CL_Str "rec")` by
      simp [CL_natRecA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
    gen_tac >>
    qspecl_then [`<| consts := CL_natRecA :: env.consts; tables := env.tables |>`, `psi`,
      `CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
          (\psi1. CL_Term_Term_const CL_Term_BConst_natRec [psi1 CL_uN])`,
      `d`, `CL_ConstantInfo_name CL_natRecA`, `[CL_Level_param CL_uN]`, `CL_natRecA`]
      mp_tac CL_Verify_denote_const >>
    simp [CL_Env_findQ_cons_self, CL_Verify_acvalWith_self] >>
    simp [CL_natRecA_def, CL_ConstantInfo_toConstantVal_def, CL_Level_substFn_def,
          CL_Level_eval_def, CL_uN_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def]) >>
  simp [CL_Semantics_natRecSuccRule_def, CL_Model_natSuccRa_def,
        CL_Model_natMotiveTy_def, CL_Model_natStepTy_def,
        CL_Verify_denote_lam, CL_Verify_denote_forallE, CL_Verify_denote_app,
        CL_Verify_denote_sort, CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.natMotiveTy_wellDenoted  Model_BasisBlocks.lean:599 *)
Theorem CL_Model_natMotiveTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_natMotiveTy psi))
Proof
  simp [CL_Model_natMotiveTy_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_SetTheory_IsTy_omega, CL_SetTheory_IsTy_univ]
QED

Theorem bb4_motive_piR:
  CL_SetTheory L ==>
  CL_SetModel_natMotiveSpace L u =
    CL_SetModel_piR L (SUC u) (CL_SetTheory_omega L) (\x. CL_SetTheory_univ L u)
Proof
  strip_tac >> rw [CL_SetModel_natMotiveSpace_def] >>
  irule CL_SetModel_piV_univ_eq_pos >>
  simp [] >> metis_tac [CL_SetTheory_natzero_mem]
QED

(* Lean: ConLeche.Model.natStepTy_wellDenoted  Model_BasisBlocks.lean:604 *)
Theorem CL_Model_natStepTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (M:'V) (z:'V).
       L.Mem M (CL_SetModel_natMotiveSpace L (psi CL_uN)) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons z (CL_Semantics_cons M rho)) CL_Model_natStepTy)
Proof
  rpt strip_tac >>
  `CL_SetTheory_IsTy L (CL_SetTheory_omega L)` by simp [CL_SetTheory_IsTy_omega] >>
  `!n. L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L M n)` by
    metis_tac [CL_SetModel_natMotive_apply, CL_SetTheory_IsTy_of_mem_univ] >>
  `L.Mem M (CL_SetModel_piR L (SUC (psi CL_uN)) (CL_SetTheory_omega L)
       (\x. CL_SetTheory_univ L (psi CL_uN)))` by
    (qpat_x_assum `L.Mem M (CL_SetModel_natMotiveSpace L (psi CL_uN))` mp_tac >>
     simp [bb4_motive_piR]) >>
  `!n. L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetModel_AppliesTo L M n /\ CL_SetModel_AppliesTo L (CL_SetModel_natSuccV L) n` by
    metis_tac [CL_SetModel_appliesTo_of_mem_piR, CL_SetModel_natSuccV_mem] >>
  simp [CL_Model_natStepTy_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_Semantics_cons_def, bb4_cons_num, CL_SetModel_IsTy_piV] >>
  rpt strip_tac >>
  fs [CL_SetModel_natSuccV_app, CL_SetTheory_natsucc_mem]
QED

(* Lean: ConLeche.Model.natZeroRa_interp  Model_BasisBlocks.lean:648 *)
Theorem CL_Model_natZeroRa_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Model_natZeroRa psi) =
         CL_SetModel_lamV L (CL_SetModel_natMotiveSpace L (psi CL_uN))
           (\(M:'V).
              CL_SetModel_lamV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                (\(z:'V). CL_SetModel_lamV L (CL_SetModel_natStepSpace L M) (\(x:'V). z))))
Proof
  rw [CL_Model_natZeroRa_def] >>
  simp [CL_Semantics_interp_def, CL_Model_natMotiveTy_interp,
        CL_Model_natStepTy_interp, CL_SetModel_bval_def, CL_Semantics_cons_def,
        bb4_cons_num, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.natSuccRa_interp  Model_BasisBlocks.lean:658 *)
Theorem CL_Model_natSuccRa_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Model_natSuccRa psi) =
         CL_SetModel_lamV L (CL_SetModel_natMotiveSpace L (psi CL_uN))
           (\(M:'V).
              CL_SetModel_lamV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                (\(z:'V).
                   CL_SetModel_lamV L (CL_SetModel_natStepSpace L M)
                     (\(s:'V).
                        CL_SetModel_lamV L (CL_SetTheory_omega L)
                          (\(n:'V).
                             CL_SetTheory_app L (CL_SetTheory_app L s n)
                               (CL_SetTheory_app L
                                  (CL_SetTheory_app L
                                     (CL_SetTheory_app L
                                        (CL_SetTheory_app L (CL_SetModel_natRecV L (psi CL_uN)) M)
                                        z)
                                     s)
                                  n))))))
Proof
  rw [CL_Model_natSuccRa_def] >>
  simp [CL_Semantics_interp_def, CL_Model_natMotiveTy_interp,
        CL_Model_natStepTy_interp, CL_SetModel_bval_def, CL_Semantics_cons_def,
        bb4_cons_num, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem bb4_rec_type:
  CL_Semantics_BConst_typeAV CL_Term_BConst_natRec [u] =
    CL_Term_Term_pi (CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u))
      (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV)
        (CL_Term_Term_pi CL_Model_natStepTy (CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))))
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def, CL_Semantics_natTyAV_def,
        CL_Semantics_natSuccAV_def, CL_Term_Term_lift_def, CL_Term_Term_liftN_def,
        CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_Model_natStepTy_def]
QED

local
  fun bb4_specs [] th = DISCH_ALL th
    | bb4_specs (x::xs) th =
        if boolSyntax.is_forall (concl th) then bb4_specs xs (Q.SPEC x th)
        else bb4_specs (x::xs) (UNDISCH th)
in
(* Lean: ConLeche.Model.natRecSpine_wellDenoted  Model_BasisBlocks.lean:672 *)
Theorem CL_Model_natRecSpine_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rho:num -> 'V) (e1:CL_Term_Term) (e2:CL_Term_Term) (e3:CL_Term_Term) (e4:CL_Term_Term).
       CL_Semantics_WellDenoted L rho e1 ==>
       CL_Semantics_WellDenoted L rho e2 ==>
       CL_Semantics_WellDenoted L rho e3 ==>
       CL_Semantics_WellDenoted L rho e4 ==>
       L.Mem (CL_Semantics_interp L rho e1) (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem (CL_Semantics_interp L rho e2)
         (CL_SetTheory_app L (CL_Semantics_interp L rho e1) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L rho e3) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho e1)) ==>
       L.Mem (CL_Semantics_interp L rho e4) (CL_SetTheory_omega L) ==>
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app
            (CL_Term_Term_app
               (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natRec [u]) e1) e2)
               e3)
            e4))
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u)) = CL_SetModel_natMotiveSpace L u` by
    simp [CL_Semantics_natTyAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
          CL_SetModel_natMotiveSpace_def] >>
  `!a1. CL_Semantics_interp L (CL_Semantics_cons a1 rho) (CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV) =
         CL_SetTheory_app L a1 (CL_SetTheory_natzero L)` by
    simp [CL_Semantics_natZeroAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
          CL_Semantics_cons_def] >>
  `!a3 a2 a1. CL_Semantics_interp L (CL_Semantics_cons a3
         (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho))) CL_Semantics_natTyAV =
         CL_SetTheory_omega L` by
    simp [CL_Semantics_natTyAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  `CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_Semantics_interp L rho e1)
          (CL_SetTheory_natzero L))` by
    metis_tac [CL_SetModel_natMotive_apply, CL_SetTheory_natzero_mem, CL_SetTheory_IsTy_of_mem_univ] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natMotiveSpace L u)` by
    simp [CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho e1))` by
    simp [CL_SetModel_natStepSpace_def, CL_SetModel_IsTy_piV] >>
  simp [CL_Semantics_WellDenoted_def, CL_Semantics_interp_def] >>
  (rpt conj_tac >|
    [mp_tac (bb4_specs [`L`, `CL_Term_BConst_natRec`,
          `[u]`,
          `rho`,
          `CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u)`,
          `CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV) (CL_Term_Term_pi (CL_Model_natStepTy) (CL_Term_Term_pi (CL_Semantics_natTyAV) (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))`,
          `CL_Semantics_interp L rho e1`]
          CL_Model_bconst_appliesTo),
     mp_tac (bb4_specs [`L`, `CL_Term_BConst_natRec`,
          `[u]`,
          `rho`,
          `CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u)`,
          `CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV`,
          `CL_Term_Term_pi (CL_Model_natStepTy) (CL_Term_Term_pi (CL_Semantics_natTyAV) (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))`,
          `CL_Semantics_interp L rho e1`,
          `CL_Semantics_interp L rho e2`]
          CL_Model_bconst_appliesTo_2),
     mp_tac (bb4_specs [`L`, `CL_Term_BConst_natRec`,
          `[u]`,
          `rho`,
          `CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u)`,
          `CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV`,
          `CL_Model_natStepTy`,
          `CL_Term_Term_pi (CL_Semantics_natTyAV) (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))`,
          `CL_Semantics_interp L rho e1`,
          `CL_Semantics_interp L rho e2`,
          `CL_Semantics_interp L rho e3`]
          CL_Model_bconst_appliesTo_3),
     mp_tac (bb4_specs [`L`, `CL_Term_BConst_natRec`,
          `[u]`,
          `rho`,
          `CL_Term_Term_pi CL_Semantics_natTyAV (CL_Term_Term_sort u)`,
          `CL_Term_Term_app (CL_Term_Term_bvar 0) CL_Semantics_natZeroAV`,
          `CL_Model_natStepTy`,
          `CL_Semantics_natTyAV`,
          `CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)`,
          `CL_Semantics_interp L rho e1`,
          `CL_Semantics_interp L rho e2`,
          `CL_Semantics_interp L rho e3`,
          `CL_Semantics_interp L rho e4`]
          CL_Model_bconst_appliesTo_4)]) >>
  simp [bb4_rec_type, CL_Model_natStepTy_interp, CL_SetTheory_IsTy_omega]
QED

end
