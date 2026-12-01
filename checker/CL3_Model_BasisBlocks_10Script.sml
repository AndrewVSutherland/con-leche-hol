Theory CL3_Model_BasisBlocks_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_SetTheory_Derive_Pt
  CLT_Verify_EnvPreds CLT_SetTheory_Derive_Omega CLT_Kernel_Name CLT_SetTheory_Basic CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Model_Env_Laws CLT_Term_Const CLT_Verify_Denote_Pinned
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_Basis_Nat CL_SetModel_Ops_3 CLT_SetModel_Value
  CLT_Kernel_Level CLT_Term_Subst CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Natrec
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote CLT_Kernel_Basis_Builder CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Model_Levels_1 CL3_Model_Levels_2
  CL3_Model_Env_EnvModel_1 CL3_SetTheory_Basic_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_BasisRules_1 CL3_Model_BasisBlocks_1
  CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5
  CL3_Model_BasisBlocks_6 CL3_Model_BasisBlocks_7 CL3_Model_BasisBlocks_8 CL3_Model_BasisBlocks_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natRecSucc_closed_local:
  CL_ConstantInfo_name CL_natRecA <> CL_natName /\
  CL_ConstantInfo_name CL_natRecA <> CL_natSuccName /\
  CL_natSuccName <> CL_ConstantInfo_name CL_natRecA /\
  MEM CL_natSuccName CL_reservedBasisNames /\
  CL_pinnedInfo CL_natSuccName = CL_natSuccA /\
  (!psi. CL_Verify_pinnedStructT CL_natSuccName psi =
         SOME (CL_Term_Term_const CL_Term_BConst_natSucc []))
Proof
  simp [CL_natRecA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_reservedBasisNames_def, CL_pinnedInfo_def, CL_Verify_pinnedStructT_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def, CL_eqName_def,
        CL_eqReflName_def, CL_Str_11]
QED

Theorem natRecSucc_params_local:
  CL_Model_EnvModel L env m ==> CL_Model_AcvalParamsAt env m
Proof
  simp [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def]
QED

Theorem natRecSucc_interp_local:
  CL_SetTheory L /\
  L.Mem (CL_Semantics_interp L rho M) (CL_SetModel_natMotiveSpace L (psi CL_uN)) /\
  L.Mem (CL_Semantics_interp L rho z)
    (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L)) /\
  L.Mem (CL_Semantics_interp L rho s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M)) /\
  L.Mem (CL_Semantics_interp L rho n) (CL_SetTheory_omega L) ==>
  CL_Semantics_interp L rho
    (CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])
      [M; z; s; CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc []) n]) =
  CL_Semantics_interp L rho (CL_Term_Term_mkAppN (CL_Model_natSuccRa psi) [M; z; s; n])
Proof
  strip_tac >>
  `L.Mem (CL_SetTheory_natsucc L (CL_Semantics_interp L rho n)) (CL_SetTheory_omega L)`
    by metis_tac [CL_SetTheory_natsucc_mem] >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
        CL_SetModel_natSuccV_app, CL_SetModel_natRecV_app, CL_SetTheory_natrec_succ,
        CL_Model_natSuccRa_interp, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Model.natRecSuccLaw  Model_BasisBlocks.lean:1299 *)
Theorem CL_Model_natRecSuccLaw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleLaw L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_name CL_natRecA)
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               F
               CL_Semantics_natRecSuccRule)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_AcvalParamsAt <| consts := CL_natRecA :: env.consts; tables := env.tables |> m2`
    by metis_tac [natRecSucc_params_local] >>
  simp_tac std_ss [CL_Model_RecRuleLaw_def, LESS_EQ_REFL] >>
  rpt conj_tac
  >- (
    gen_tac >> disch_tac >>
    qabbrev_tac `psi = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us` >>
    qexists_tac `CL_Model_natSuccRa psi` >>
    rpt conj_tac
    >- (
      qpat_x_assum `CL_Model_AcvalParamsAt _ m2`
        (fn h => REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
      `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us = psi`
        by simp [Abbr `psi`] >>
      asm_rewrite_tac [] >>
      drule_all CL_Model_denote_natRec_succRhs >> simp [])
    >- simp [CL_Model_natSuccRa_wellDenoted]
    >- simp [CL_Semantics_natRecSuccRule_def] >>
    `(<| consts := env.consts; tables := env.tables |> : CL_Env) = env`
      by simp [CL_Env_component_equality] >>
    `CL_Env_findQ <| consts := CL_natRecA :: env.consts; tables := env.tables |> CL_natSuccName = SOME CL_natSuccA`
      by simp [CL_Env_findQ_cons, natRecSucc_closed_local] >>
    rpt (gen_tac ORELSE disch_tac) >>
    `cvj = CL_ConstantInfo_toConstantVal CL_natSuccA /\ cnP = 0`
      by (qpat_x_assum `CL_Env_findQ _ (CL_Semantics_natRecSuccRule.ctor) = _` mp_tac >>
          simp [CL_Semantics_natRecSuccRule_def, CL_natSuccA_def,
                CL_ConstantInfo_toConstantVal_def]) >>
    qpat_x_assum `cvj = _` SUBST_ALL_TAC >>
    qpat_x_assum `cnP = _` SUBST_ALL_TAC >>
    `?n. ys = [n]` by fs [GSYM LENGTH_EQ_1, CL_Semantics_natRecSuccRule_def] >>
    TRY (qpat_x_assum `ys = [_]` SUBST_ALL_TAC) >>
    `CL_Verify_denote m2 <| consts := CL_natRecA :: env.consts; tables := env.tables |> phi 0
         (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us
           (CL_ConstantInfo_toConstantVal CL_natRecA).type) =
         SOME (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
           (CL_Term_Term_pi
             (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
             (CL_Term_Term_pi CL_Model_natStepTy (CL_Term_Term_pi
               (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))`
      by (irule CL_Model_natRecTyRead >> simp [Abbr `psi`] >> metis_tac []) >>
    `TVja = CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                           (CL_Term_Term_const CL_Term_BConst_nat [])`
      by (qpat_x_assum `CL_Verify_denote _ _ _ _
             (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natSuccA).levelParams _ _) = SOME TVja`
            mp_tac >>
          qpat_x_assum `CL_Model_AcvalParamsAt _ m2`
            (fn h => REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
          `!ph. CL_Verify_denote m2 <|consts := CL_natRecA :: env.consts; tables := env.tables|>
                  ph 0 (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
                SOME (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                                     (CL_Term_Term_const CL_Term_BConst_nat []))`
            by (gen_tac >> asm_rewrite_tac [] >>
                irule CL_Model_denote_natSuccTy >> metis_tac [natRecSucc_closed_local]) >>
          asm_rewrite_tac [SOME_11] >> metis_tac []) >>
    `L.Mem (CL_Semantics_interp L rho n) (CL_SetTheory_omega L)`
      by (qpat_x_assum `CL_Model_TeleFitPA L rho TVja [n] restC` mp_tac >>
          simp [Once CL_Model_TeleFitPA_cases, CL_Semantics_interp_def, CL_SetModel_bval_def]) >>
    `!ph. m2 CL_natSuccName ph = CL_Term_Term_const CL_Term_BConst_natSucc []`
      by (gen_tac >> simp [CL_Verify_acvalWith_ne, natRecSucc_closed_local] >>
          irule CL_Model_EnvModel_acval_pinned >> simp [natRecSucc_closed_local] >> metis_tac []) >>
    `m2 (CL_ConstantInfo_name CL_natRecA) psi =
         CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]`
      by simp [CL_Verify_acvalWith_self] >>
    `?M z s. xs = [M; z; s] /\
      L.Mem (CL_Semantics_interp L rho M) (CL_SetModel_natMotiveSpace L (psi CL_uN)) /\
      L.Mem (CL_Semantics_interp L rho z)
        (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L)) /\
      L.Mem (CL_Semantics_interp L rho s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M))`
      by (`TVa = CL_Term_Term_pi (CL_Model_natMotiveTy psi)
           (CL_Term_Term_pi
             (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
             (CL_Term_Term_pi CL_Model_natStepTy (CL_Term_Term_pi
               (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))))` by metis_tac [SOME_11] >>
          qpat_x_assum `CL_Model_TeleFitPA L rho TVa (xs ++ [_]) restR`
            (fn fit => qpat_x_assum `TVa = _`
              (fn eq => assume_tac (REWRITE_RULE [eq] fit))) >>
          qpat_x_assum `CL_SetTheory L` (fn st =>
            mp_tac (Q.SPECL [`psi`, `rho`, `xs`] (MATCH_MP CL_Model_natRecTelescope st))) >>
          impl_tac >- simp [] >>
          disch_then drule >> metis_tac []) >>
    (* Use the two specialized leaf equations rather than unfolding m2. *)
    qpat_x_assum `m2 = _` (K ALL_TAC) >>
    simp [CL_Semantics_natRecSuccRule_def, CL_Term_Term_mkAppN_def,
          CL_Model_natSuccRa_transport,
          REWRITE_RULE [CL_Term_Term_mkAppN_def] natRecSucc_interp_local])
  >- (irule CL_Model_natRecSuccExtra >> metis_tac [])
  >- (irule CL_Model_natRecSuccFit >> metis_tac [])
QED
