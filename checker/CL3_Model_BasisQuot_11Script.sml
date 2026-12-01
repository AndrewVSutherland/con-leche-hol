Theory CL3_Model_BasisQuot_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CL_Verify_Denote_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CLT_Verify_Level CLT_Verify_Denote CLT_SetModel_Value CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_3 CLT_SetModel_Ops
  CLT_SetTheory_Derive_TypeU CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_Semantics_WellDenoted
  CL_Semantics_WellDenoted_1 CLT_Kernel_Basis_Quot CLT_Kernel_Basis CLT_Kernel_ExprOps CLT_Verify_EnvPreds
  CL_SetModel_Ops_1 CLT_SetTheory_Derive_Pt CL3_Verify_Denote_Pinned_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4
  CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
  CL3_Model_BasisQuot_10 CLT_Kernel_Basis_Builder CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_eqLeaf  Model_BasisQuot.lean:1308 *)
Theorem CL_Model_denote_eqLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (psi:CL_Name -> num) (l:CL_Level).
          ~(CL_ConstantInfo_name c0 = CL_eqName) ==>
          CL_Verify_EqStored env ==>
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_eqName [l]) =
               SOME (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [l])))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Verify_EqStored env` (strip_assume_tac o REWRITE_RULE [CL_Verify_EqStored_def]) >>
  `CL_eqName <> CL_ConstantInfo_name c0` by metis_tac [] >>
  fs [Once CL_Verify_denote_def, CL_Env_findQ_def, FIND_thm, CL_Verify_acvalWith_def]
QED

(* Lean: ConLeche.Model.IsTy_relV_app  Model_BasisQuot.lean:1321 *)
Theorem CL_Model_IsTy_relV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Aset:'V) (R:'V) (a:'V) (b:'V).
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       L.Mem a Aset ==>
       L.Mem b Aset ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L R a) b))
Proof
  rw [CL_SetModel_relSpace_def] >>
  `L.Mem (CL_SetTheory_app L R a)
     (CL_SetModel_piV L Aset (\x. CL_SetTheory_univ L 0))` by
    (qspecl_then [`L`, `Aset`, `R`, `a`,
        `\x. CL_SetModel_piV L Aset (\y. CL_SetTheory_univ L 0)`]
       mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L R a) b) (CL_SetTheory_univ L 0)` by
    (qspecl_then [`L`, `Aset`, `CL_SetTheory_app L R a`, `b`,
        `\x. CL_SetTheory_univ L 0`] mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.relApp_data  Model_BasisQuot.lean:1327 *)
Theorem CL_Model_relApp_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (j:num) (k:num) (rho:num -> 'V) (Aset:'V) (R:'V) (a:'V) (b:'V).
       rho i = R ==>
       rho j = a ==>
       rho k = b ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       L.Mem a Aset ==>
       L.Mem b Aset ==>
       CL_SetTheory_IsTy L Aset ==>
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar i) (CL_Term_Term_bvar j))
            (CL_Term_Term_bvar k)) /\
       CL_Semantics_interp L rho
         (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar i) (CL_Term_Term_bvar j))
            (CL_Term_Term_bvar k)) =
         CL_SetTheory_app L (CL_SetTheory_app L R a) b)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rpt (disch_then strip_assume_tac) >>
  fs [CL_SetModel_relSpace_def] >>
  `L.Mem (CL_SetTheory_app L R a)
     (CL_SetModel_piV L Aset (\x. CL_SetTheory_univ L 0))` by
    (qspecl_then [`L`, `Aset`, `R`, `a`,
        `\x. CL_SetModel_piV L Aset (\y. CL_SetTheory_univ L 0)`]
       mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_bvar,
        CL_Semantics_interp_bvar, CL_Semantics_interp_app] >>
  conj_tac
  >- (qspecl_then [`L`, `Aset`, `R`, `a`,
        `\x. CL_SetModel_piV L Aset (\y. CL_SetTheory_univ L 0)`]
       mp_tac CL_SetModel_appliesTo_of_mem_piV >> simp []) >>
  qspecl_then [`L`, `Aset`, `CL_SetTheory_app L R a`, `b`,
      `\x. CL_SetTheory_univ L 0`] mp_tac CL_SetModel_appliesTo_of_mem_piV >> simp []
QED

(* Lean: ConLeche.Model.quotSoundTy  Model_BasisQuot.lean:1361 *)
Definition CL_Model_quotSoundTy_def:
  (CL_Model_quotSoundTy : CL_Term_Term -> num -> CL_Term_Term) (E:CL_Term_Term) (u:num) =
    CL_Term_Term_pi (CL_Term_Term_sort u)
      (CL_Term_Term_pi CL_Model_quotRelTy
         (CL_Term_Term_pi (CL_Term_Term_bvar 1)
            (CL_Term_Term_pi (CL_Term_Term_bvar 2)
               (CL_Term_Term_pi
                  (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))
                     (CL_Term_Term_bvar 0))
                  (CL_Term_Term_app
                     (CL_Term_Term_app (CL_Term_Term_app E (CL_Model_quotApp u 4 3))
                        (CL_Model_quotMkApp u 4 3 2))
                     (CL_Model_quotMkApp u 4 3 1))))))
End

Theorem quotSound_name_distinct[local]:
  CL_ConstantInfo_name CL_quotSoundA <> CL_quotName /\
  CL_ConstantInfo_name CL_quotSoundA <> CL_quotMkName /\
  CL_ConstantInfo_name CL_quotSoundA <> CL_eqName
Proof
  EVAL_TAC
QED

Theorem quotSound_type_expr[local]:
  (CL_ConstantInfo_toConstantVal CL_quotSoundA).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
      (CL_Expr_forallE
        (CL_Expr_forallE (CL_Expr_bvar 0)
          (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_sort CL_Level_zero)))
        (CL_Expr_forallE (CL_Expr_bvar 1)
          (CL_Expr_forallE (CL_Expr_bvar 2)
            (CL_Expr_forallE
              (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 1)) (CL_Expr_bvar 0))
              (CL_Expr_app
                (CL_Expr_app
                  (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param CL_uN])
                    (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param CL_uN])
                      (CL_Expr_bvar 4)) (CL_Expr_bvar 3)))
                  (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotMkName [CL_Level_param CL_uN])
                    (CL_Expr_bvar 4)) (CL_Expr_bvar 3)) (CL_Expr_bvar 2)))
                (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotMkName [CL_Level_param CL_uN])
                  (CL_Expr_bvar 4)) (CL_Expr_bvar 3)) (CL_Expr_bvar 1)))))))
Proof
  simp [CL_quotSoundA_def, CL_ConstantInfo_toConstantVal_def, CL_quotRel_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_piA_def, CL_BasisDSL_srt_def,
        CL_BasisDSL_u_def, CL_BasisDSL_bv_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

(* Lean: ConLeche.Model.denote_quotSoundA_type  Model_BasisQuot.lean:1371 *)
Theorem CL_Model_denote_quotSoundA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (x:CL_Name) (psi:CL_Name -> num).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          CL_Verify_EqStored env ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotSoundA) A)
            <| consts := (CL_quotSoundA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_quotSoundA).type =
            SOME
              (CL_Model_quotSoundTy
                 (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]))
                 (psi CL_uN))))
Proof
  rpt strip_tac >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotSoundA) A)
       <| consts := CL_quotSoundA :: env.consts; tables := env.tables |> psi d
       (CL_Expr_const CL_quotName [CL_Level_param CL_uN]) =
       SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])` by
    (qspecl_then [`L`] mp_tac CL_Model_denote_quotLeaf >>
     simp [quotSound_name_distinct] >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`A`, `q`, `CL_quotSoundA`, `psi`] mp_tac) >>
     simp [quotSound_name_distinct, CL_Level_eval_def]) >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotSoundA) A)
       <| consts := CL_quotSoundA :: env.consts; tables := env.tables |> psi d
       (CL_Expr_const CL_quotMkName [CL_Level_param CL_uN]) =
       SOME (CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN])` by
    (qspecl_then [`L`] mp_tac CL_Model_denote_quotMkLeaf >>
     simp [quotSound_name_distinct] >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`A`, `x`, `CL_quotSoundA`, `psi`] mp_tac) >>
     simp [quotSound_name_distinct, CL_Level_eval_def]) >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotSoundA) A)
       <| consts := CL_quotSoundA :: env.consts; tables := env.tables |> psi d
       (CL_Expr_const CL_eqName [CL_Level_param CL_uN]) =
       SOME (m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]))` by
    metis_tac [CL_Model_denote_eqLeaf, quotSound_name_distinct] >>
  simp [quotSound_type_expr,
        CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_app,
        CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def,
        CL_Model_quotRelTy_def, CL_Model_quotApp_def, CL_Model_quotMkApp_def,
        CL_Model_quotSoundTy_def]
QED

(* Lean: ConLeche.Model.WellDenoted_pi_zero  Model_BasisQuot.lean:1416 *)
Theorem CL_Model_WellDenoted_pi_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_WellDenoted L rho Aa ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) B) (CL_SetTheory_univZero L)) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa B) /\
       L.Mem (CL_Semantics_interp L rho (CL_Term_Term_pi Aa B)) (CL_SetTheory_univZero L))
Proof
  rpt strip_tac
  >- (simp [CL_Semantics_WellDenoted_pi] >> rpt strip_tac >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_univ_zero]) >>
  simp [CL_Semantics_interp_pi] >>
  `CL_SetModel_piV L (CL_Semantics_interp L rho Aa)
     (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B) =
   CL_SetModel_piR L 0 (CL_Semantics_interp L rho Aa)
     (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B)` by
    simp [CL_SetModel_piV_def, CL_SetModel_propN_def] >>
  simp [CL_SetModel_piR_zero_mem_univZero]
QED
