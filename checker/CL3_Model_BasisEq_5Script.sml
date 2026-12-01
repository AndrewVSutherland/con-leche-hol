Theory CL3_Model_BasisEq_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Basis_Names CLT_Kernel_Basis_Eq CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_Verify_EnvPreds CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Denote CL3_Semantics_EqTower_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Level_1 CL3_Verify_EnvPreds_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Semantics_BasisRules_1 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3
  CL3_Model_BasisEq_4 CLT_Kernel_Basis_Builder CLT_Kernel_Level CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eqRec_names_distinct[local]:
  CL_ConstantInfo_name CL_eqRecA <> CL_eqName /\
  CL_ConstantInfo_name CL_eqRecA <> CL_eqReflName /\
  CL_eqReflName <> CL_ConstantInfo_name CL_eqRecA
Proof
  simp [CL_ConstantInfo_name_def, CL_eqRecA_def, CL_ConstantInfo_toConstantVal_def,
        CL_eqReflName_def, CL_eqName_def, CL_Str_11]
QED

Theorem denote_eqRec_leaves[local]:
  !(L:'V CL_SetTheory_ops) env m A psi.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Env_findQ env CL_eqName = SOME CL_eqI /\
    CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA /\
    (!p. m CL_eqName p = CL_Semantics_eqValT p) /\
    (!p. m CL_eqReflName p = CL_Semantics_eqReflValT p) ==>
    ((!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) A)
      <| consts := CL_eqRecA :: env.consts; tables := env.tables |>
      psi d (CL_Expr_const CL_eqName [CL_Level_param CL_uN]) =
      SOME (CL_Semantics_eqValT psi)) /\
     (!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) A)
      <| consts := CL_eqRecA :: env.consts; tables := env.tables |>
      psi d (CL_Expr_const CL_eqReflName [CL_Level_param CL_uN]) =
      SOME (CL_Semantics_eqReflValT psi)))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspec_then `L` mp_tac CL_Model_denote_eqPinLeaf >>
      simp [eqRec_names_distinct] >> disch_then (qspecl_then [`env`, `CL_eqRecA`, `m`] mp_tac) >>
      simp [eqRec_names_distinct] >> disch_then (qspecl_then [`A`, `psi`] mp_tac) >>
      simp [eqRec_names_distinct])
  >> `CL_Env_findQ <| consts := CL_eqRecA :: env.consts; tables := env.tables |>
       CL_eqReflName = SOME CL_eqReflA` by
    fs [CL_Env_findQ_def, FIND_thm, eqRec_names_distinct]
  >> ` (CL_ConstantInfo_toConstantVal CL_eqReflA).levelParams = [CL_uN]` by
    simp [CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_uN_def,
          CL_BasisDSL_bn_def, CL_uN_def]
  >> `CL_Level_substFn psi [CL_uN] [CL_Level_param CL_uN] = psi` by
    (qspecl_then [`psi`, `[CL_uN]`] mp_tac CL_Level_substFn_param_self >> simp [])
  >> gen_tac
  >> qspecl_then [`<| consts := CL_eqRecA :: env.consts; tables := env.tables |>`,
                 `psi`, `CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) A`,
                 `d`, `CL_eqReflName`, `[CL_Level_param CL_uN]`, `CL_eqReflA`]
       mp_tac CL_Verify_denote_const
  >> simp [CL_Verify_acvalWith_ne, eqRec_names_distinct]
QED

val eqRec_denote_simps =
  [CL_Verify_denote_forallE, CL_Verify_denote_lam, CL_Verify_denote_sort,
   CL_Verify_denote_app, CL_Verify_denote_fvar, CL_Expr_instantiate1_def,
   CL_Level_eval_def, CL_Model_eqRecMotiveTy_def, CL_Model_eqRecMinorTy_def,
   CL_Model_eqSpine_def, CL_Model_eqReflSpine_def];

(* Lean: ConLeche.Model.denote_eqRecA_type  Model_BasisEq.lean:594 *)
Theorem CL_Model_denote_eqRecA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
          (!(psi1:CL_Name -> num). m CL_eqName psi1 = CL_Semantics_eqValT psi1) ==>
          (!(psi1:CL_Name -> num). m CL_eqReflName psi1 = CL_Semantics_eqReflValT psi1) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) A)
            <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_eqRecA).type =
            SOME (CL_Model_eqRecTy psi)))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `env`, `m`, `A`, `psi`] mp_tac denote_eqRec_leaves >>
  simp [] >> strip_tac >>
  CONV_TAC (LAND_CONV (RAND_CONV (SIMP_CONV (srw_ss())
    [CL_eqRecA_def, CL_ConstantInfo_toConstantVal_def, CL_eqRecMotive_def,
     CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_srt_def,
     CL_BasisDSL_u_def, CL_BasisDSL_u1_def, CL_BasisDSL_bv_def,
     CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def,
     CL_BasisDSL_uN_def, CL_BasisDSL_u1N_def, CL_BasisDSL_bn_def,
     GSYM CL_uN_def, GSYM CL_u1N_def]))) >>
  asm_simp_tac (srw_ss()) (CL_Model_eqRecTy_def :: eqRec_denote_simps)
QED

(* Lean: ConLeche.Model.denote_eqRec_rhs  Model_BasisEq.lean:644 *)
Theorem CL_Model_denote_eqRec_rhs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
          (!(psi1:CL_Name -> num). m CL_eqName psi1 = CL_Semantics_eqValT psi1) ==>
          (!(psi1:CL_Name -> num). m CL_eqReflName psi1 = CL_Semantics_eqReflValT psi1) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) A)
            <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_Semantics_eqRecRule).rhs =
            SOME (CL_Model_eqRecRa psi)))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `env`, `m`, `A`, `psi`] mp_tac denote_eqRec_leaves >>
  simp [] >> strip_tac >>
  asm_simp_tac (srw_ss()) (eqRec_denote_simps @
    [CL_Semantics_eqRecRule_def, CL_Model_eqRecRa_def])
QED
