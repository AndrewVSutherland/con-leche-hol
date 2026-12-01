Theory CL3_Model_BasisQuot_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetModel_Ops_2 CLT_Term_Syntax CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CLT_Semantics_WellDenoted
  CLT_SetTheory_Derive_Quot CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL_Verify_Denote_1
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names
  CLT_Kernel_Basis_Quot CLT_Kernel_Basis_Builder CLT_Kernel_Level CLT_Verify_EnvPreds CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_Verify_Denote_Pinned_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Semantics_BasisRules_1
  CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5
  CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
  CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13
  CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem lift_cons_index_local:
  CL_Semantics_cons x rho i = if i = 0 then x else rho (i - 1)
Proof
  Cases_on `i` >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.quotLiftTy_mem  Model_BasisQuot.lean:1952 *)
Theorem CL_Model_quotLiftTy_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (u:num) (v:num).
       (!(rho':num -> 'V) (TT:'V) (x:'V) (y:'V).
          L.Mem TT (CL_SetTheory_univ L v) ==>
          L.Mem x TT ==>
          L.Mem y TT ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho' E) TT) x) y =
            CL_SetTheory_eqv L x y) ==>
       (!(rho':num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
          CL_Semantics_WellDenoted L rho' Aa ==>
          CL_Semantics_WellDenoted L rho' la ==>
          CL_Semantics_WellDenoted L rho' ra ==>
          L.Mem (CL_Semantics_interp L rho' Aa) (CL_SetTheory_univ L v) ==>
          L.Mem (CL_Semantics_interp L rho' la) (CL_Semantics_interp L rho' Aa) ==>
          L.Mem (CL_Semantics_interp L rho' ra) (CL_Semantics_interp L rho' Aa) ==>
          CL_Semantics_WellDenoted L rho'
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra) /\
          L.Mem
            (CL_Semantics_interp L rho' (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra))
            (CL_SetTheory_univZero L)) ==>
       (!(rho:num -> 'V).
          L.Mem (CL_SetModel_quotLiftV L u v) (CL_Semantics_interp L rho (CL_Model_quotLiftTy E u v))))
Proof
  rpt strip_tac >>
  qsuff_tac `CL_Semantics_interp L rho (CL_Model_quotLiftTy E u v) =
    CL_SetModel_piV L (CL_SetTheory_univ L u) (\Aset.
      CL_SetModel_piV L (CL_SetModel_relSpace L Aset) (\R.
        CL_SetModel_piV L (CL_SetTheory_univ L v) (\B.
          CL_SetModel_piV L (CL_SetModel_piV L Aset (\z. B)) (\f.
            CL_SetModel_piV L (CL_SetModel_quotInvSpace L Aset R f) (\h.
              CL_SetModel_piV L (CL_SetTheory_quotSet L u Aset R) (\z. B))))))`
  >- (disch_then SUBST1_TAC >> simp [CL_SetModel_quotLiftV_mem]) >>
  simp [CL_Model_quotLiftTy_def, CL_Semantics_interp_pi,
        CL_Semantics_interp_sort, CL_Model_quotRelTy_interp,
        CL_Semantics_interp_bvar, lift_cons_index_local] >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  rename1 `L.Mem f (CL_SetModel_piV L Aset (\z. B))` >>
  rename1 `L.Mem R (CL_SetModel_relSpace L Aset)` >>
  `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `CL_Semantics_interp L
      (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
      (CL_Model_quotLiftInvTy E) = CL_SetModel_quotInvSpace L Aset R f` by
    (mp_tac (Q.SPECL [`E`,`v`,`Aset`,`R`,`B`,`f`,`rho`]
      (MP (Q.SPEC `L` CL_Model_quotLiftInvTy_data) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
     simp []) >>
  asm_rewrite_tac [] >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  rename1 `L.Mem h (CL_SetModel_quotInvSpace L Aset R f)` >>
  mp_tac (Q.SPECL [`u`,`4`,`3`,
    `CL_Semantics_cons h (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))`,
    `Aset`,`R`] (MP (Q.SPEC `L` CL_Model_quotApp_data) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  simp [lift_cons_index_local]
QED

Theorem lift_name_not_eq_local:
  CL_ConstantInfo_name CL_quotLiftA <> CL_eqName
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_quotLiftA_def, CL_quotLiftName_def, CL_quotName_def, CL_eqName_def]
QED

Theorem lift_name_not_quot_local:
  CL_ConstantInfo_name CL_quotLiftA <> CL_quotName
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_quotLiftA_def, CL_quotLiftName_def, CL_quotName_def]
QED

Theorem lift_type_expr_local:
  (CL_ConstantInfo_toConstantVal CL_quotLiftA).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
      (CL_Expr_forallE
        (CL_Expr_forallE (CL_Expr_bvar 0)
          (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_sort CL_Level_zero)))
        (CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_vN))
          (CL_Expr_forallE (CL_Expr_forallE (CL_Expr_bvar 2) (CL_Expr_bvar 1))
            (CL_Expr_forallE
              (CL_Expr_forallE (CL_Expr_bvar 3)
                (CL_Expr_forallE (CL_Expr_bvar 4)
                  (CL_Expr_forallE
                    (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 4) (CL_Expr_bvar 1)) (CL_Expr_bvar 0))
                    (CL_Expr_app
                      (CL_Expr_app
                        (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param CL_vN]) (CL_Expr_bvar 4))
                        (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 2)))
                      (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 1))))))
              (CL_Expr_forallE
                (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param CL_uN])
                  (CL_Expr_bvar 4)) (CL_Expr_bvar 3)) (CL_Expr_bvar 3))))))
Proof
  simp [CL_quotLiftA_def, CL_ConstantInfo_toConstantVal_def, CL_quotRel_def,
        CL_quotLiftF_def, CL_quotLiftH_def, CL_BasisDSL_pi_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_piA_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_u_def,
        CL_BasisDSL_v_def, CL_BasisDSL_uN_def, CL_BasisDSL_vN_def,
        CL_BasisDSL_bn_def, CL_uN_def, CL_vN_def]
QED

val lift_denote_simps =
  [CL_Verify_denote_lam, CL_Verify_denote_forallE, CL_Verify_denote_sort,
   CL_Verify_denote_app, CL_Verify_denote_fvar, CL_Expr_instantiate1_def,
   CL_Model_quotRelTy_def, CL_Model_quotLiftInvTy_def, CL_Level_eval_def];

(* Lean: ConLeche.Model.denote_quotLiftA_type  Model_BasisQuot.lean:1993 *)
Theorem CL_Model_denote_quotLiftA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (psi:CL_Name -> num).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Verify_EqStored env ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA) A)
            <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_quotLiftA).type =
            SOME
              (CL_Model_quotLiftTy
                 (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
                 (psi CL_uN)
                 (psi CL_vN))))
Proof
  rpt strip_tac >>
  `!d:num. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA) A)
      <| consts := CL_quotLiftA :: env.consts; tables := env.tables |>
      psi d (CL_Expr_const CL_eqName [CL_Level_param CL_vN]) =
      SOME (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))` by
    (mp_tac (Q.SPECL [`A`,`CL_quotLiftA`,`psi`,`CL_Level_param CL_vN`]
      (MP (Q.SPECL [`env`,`m`] (MP (Q.SPEC `L` CL_Model_denote_eqLeaf)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)))
        (ASSUME ``CL_Model_EnvModel (L:'V CL_SetTheory_ops) env m``))) >>
     simp [lift_name_not_eq_local]) >>
  `!d:num. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA) A)
      <| consts := CL_quotLiftA :: env.consts; tables := env.tables |>
      psi d (CL_Expr_const CL_quotName [CL_Level_param CL_uN]) =
      SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])` by
    (mp_tac (Q.SPECL [`A`,`q`,`CL_quotLiftA`,`psi`]
      (MP (Q.SPECL [`env`,`m`] (MP (Q.SPEC `L` CL_Model_denote_quotLeaf)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)))
        (ASSUME ``CL_Model_EnvModel (L:'V CL_SetTheory_ops) env m``))) >>
     simp [lift_name_not_quot_local, CL_Level_eval_def]) >>
  asm_simp_tac (srw_ss ())
    ([lift_type_expr_local, CL_Model_quotLiftTy_def, CL_Model_quotApp_def] @ lift_denote_simps)
QED

(* Lean: ConLeche.Model.quotLiftRa  Model_BasisQuot.lean:2040 *)
Definition CL_Model_quotLiftRa_def:
  (CL_Model_quotLiftRa : CL_Term_Term -> num -> num -> CL_Term_Term) (E:CL_Term_Term) (u:num) (v:num) =
    CL_Term_Term_lam (CL_Term_Term_sort u)
      (CL_Term_Term_lam CL_Model_quotRelTy
         (CL_Term_Term_lam (CL_Term_Term_sort v)
            (CL_Term_Term_lam (CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))
               (CL_Term_Term_lam (CL_Model_quotLiftInvTy E)
                  (CL_Term_Term_lam (CL_Term_Term_bvar 4)
                     (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0)))))))
End

(* Lean: ConLeche.Model.denote_quotLift_rhs  Model_BasisQuot.lean:2049 *)
Theorem CL_Model_denote_quotLift_rhs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Verify_EqStored env ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA) A)
            <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_Semantics_quotLiftRule).rhs =
            SOME
              (CL_Model_quotLiftRa
                 (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
                 (psi CL_uN)
                 (psi CL_vN))))
Proof
  rpt strip_tac >>
  `!d:num. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA) A)
      <| consts := CL_quotLiftA :: env.consts; tables := env.tables |>
      psi d (CL_Expr_const CL_eqName [CL_Level_param CL_vN]) =
      SOME (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))` by
    (mp_tac (Q.SPECL [`A`,`CL_quotLiftA`,`psi`,`CL_Level_param CL_vN`]
      (MP (Q.SPECL [`env`,`m`] (MP (Q.SPEC `L` CL_Model_denote_eqLeaf)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)))
        (ASSUME ``CL_Model_EnvModel (L:'V CL_SetTheory_ops) env m``))) >>
     simp [lift_name_not_eq_local]) >>
  asm_simp_tac (srw_ss ())
    ([CL_Semantics_quotLiftRule_def, CL_Model_quotLiftRa_def] @ lift_denote_simps)
QED
