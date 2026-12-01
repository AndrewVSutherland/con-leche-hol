Theory CL3_Model_BasisBlocks_8
Ancestors
  CL_EvalLemmas CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_EnvPreds
  CLT_Kernel_Basis_Nat CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Kernel_Basis_Builder CL_Semantics_Interp_1 CLT_SetTheory_Derive_Omega CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Term_Subst CLT_SetModel_Value
  CL_Verify_Denote_Inst_1 CL_Semantics_Kit_1 CLT_Kernel_Level CLT_Kernel_Inductives_IotaEq
  CLT_Verify_Denote_OpenVars CL_Verify_Level_1 CLT_Verify_Denote_Pinned CLT_Semantics_WellDenoted
  CLT_Kernel_CoreDefs CLT_Verify_Level CLT_Verify_Denote CLT_SetTheory_Basic CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_BasisRules_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_Model_Env_EnvModel_1 CL3_SetTheory_Basic_1 CL3_Model_Env_Laws_1 CL3_Model_Levels_1
  CL3_Model_Levels_2 CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3
  CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5 CL3_Model_BasisBlocks_6 CL3_Model_BasisBlocks_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natRec_name_distinct:
  CL_ConstantInfo_name CL_natRecA <> CL_natZeroName /\
  CL_ConstantInfo_name CL_natRecA <> CL_natSuccName /\
  CL_ConstantInfo_name CL_natRecA <> CL_natName
Proof
  EVAL_TAC
QED

Theorem natRec_find_tail:
  !(env:CL_Env) n. CL_ConstantInfo_name CL_natRecA <> n ==>
    CL_Env_findQ <| consts := CL_natRecA :: env.consts; tables := env.tables |> n =
    CL_Env_findQ env n
Proof
  rpt strip_tac >> simp [CL_Env_findQ_cons] >>
  `(<| consts := env.consts; tables := env.tables |> : CL_Env) = env`
    by simp [CL_Env_component_equality] >> simp []
QED

Theorem natRec_zero_row:
  CL_Semantics_natRecZeroRule.ctor = CL_natZeroName /\
  CL_Semantics_natRecZeroRule.nfields = 0 /\
  CL_Semantics_natRecZeroRule.fire = CL_RecRuleFire_plain
Proof
  simp [CL_Semantics_natRecZeroRule_def]
QED

Theorem natRec_succ_row:
  CL_Semantics_natRecSuccRule.ctor = CL_natSuccName /\
  CL_Semantics_natRecSuccRule.nfields = 1 /\
  CL_Semantics_natRecSuccRule.fire = CL_RecRuleFire_plain
Proof
  simp [CL_Semantics_natRecSuccRule_def]
QED

(* Lean: ConLeche.Model.natRecSuccExtra  Model_BasisBlocks.lean:1065 *)
Theorem CL_Model_natRecSuccExtra:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleExtra L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_name CL_natRecA)
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               F
               CL_Semantics_natRecSuccRule)))
Proof
  rpt strip_tac >>
  mp_tac (DISCH_ALL (Q.INST [`rl` |-> `CL_Semantics_natRecSuccRule`]
    (SPEC_ALL (UNDISCH_ALL (SPEC_ALL (UNDISCH (SPEC_ALL (UNDISCH (SPEC_ALL
       CL_Model_natRecExtra))))))))) >>
  simp [] >>
  impl_tac
  >- (simp [natRec_succ_row, natRec_find_tail, natRec_name_distinct, CL_natSuccA_def] >>
      rpt strip_tac >> gvs [] >> EVAL_TAC) >>
  impl_tac
  >- (simp [natRec_succ_row, natRec_find_tail, natRec_name_distinct, CL_natSuccA_def] >>
      rpt strip_tac >> gvs []) >>
  simp []
QED

Theorem natRec_fit_cons:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a :: ass) rest <=>
    L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
    CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) ass rest
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem natRec_fit_nil:
  CL_Model_TeleFitPA L rho TT [] rest <=> rest = TT
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem natRec_motive_inst_interp:
  CL_SetTheory L ==>
  CL_Semantics_interp L rho
    (CL_Term_Term_inst
      (CL_Term_Term_inst
        (CL_Term_Term_inst (CL_Term_Term_liftN 3 M 0) z 2) s 1) maj 0) =
    CL_Semantics_interp L rho M
Proof
  strip_tac >>
  simp [Once CL_Semantics_interp_inst] >>
  simp [Once CL_Semantics_interp_inst] >>
  first_assum (fn th => simp [CL_Semantics_instE_def,
    SIMP_RULE (srw_ss()) []
      (Q.SPECL [`M`, `z`, `2`] (MATCH_MP CL_Model_interp_liftN_succ_inst th))]) >>
  AP_THM_TAC >> AP_TERM_TAC >> rw [FUN_EQ_THM] >> TRY decide_tac
QED

(* Lean: ConLeche.Model.natRecFit_core  Model_BasisBlocks.lean:1092 *)
Theorem CL_Model_natRecFit_core:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:CL_Term_Term list).
       LENGTH xs = 3 ==>
       (!(mid:CL_Term_Term).
          CL_Model_TeleFitPA L rho
            (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
               (CL_Term_Term_pi
                  (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
                  (CL_Term_Term_pi CL_Model_natStepTy
                     (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                        (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))
            xs
            mid ==>
          (!(maj:CL_Term_Term).
             L.Mem (CL_Semantics_interp L rho maj) (CL_SetTheory_omega L) ==>
             (?(restR:CL_Term_Term).
                CL_Model_TeleFitPA L rho
                  (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
                     (CL_Term_Term_pi
                        (CL_Term_Term_app (CL_Term_Term_bvar 0)
                           (CL_Term_Term_const CL_Term_BConst_natZero []))
                        (CL_Term_Term_pi CL_Model_natStepTy
                           (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                              (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))
                  (xs ++ [] ++ [maj])
                  restR /\
                L.Mem (CL_Semantics_interp L rho restR) (CL_SetTheory_univ L (psi CL_uN))))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Cases_on `xs` >> fs [] >> Cases_on `t` >> fs [] >>
  Cases_on `t'` >> fs [] >>
  `t = []` by (Cases_on `t` >> fs [] >> decide_tac) >> gvs [] >>
  simp [natRec_fit_cons, natRec_fit_nil, CL_Term_Term_inst_def,
        CL_Term_Term_liftN_zero, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  fs [natRec_fit_cons, CL_Term_Term_inst_def, CL_Term_Term_liftN_zero,
      CL_Model_natMotiveTy_interp] >>
  rpt strip_tac >> simp [natRec_motive_inst_interp] >>
  irule CL_SetModel_natMotive_apply >> simp []
QED

val natRec_stripPis =
  List.map (fn n => SIMP_RULE (srw_ss()) []
    (Q.INST [`k` |-> n] (SPEC_ALL (List.nth (CONJUNCTS CL_Expr_stripPis_def, 1)))))
    [`0`, `1`, `2`];

(* Lean: ConLeche.Model.natRec_motiveLevel  Model_BasisBlocks.lean:1126 *)
Theorem CL_Model_natRec_motiveLevel:
  !(us:CL_Level list) (pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
    CL_Expr_stripPis 3
      (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us
         (CL_ConstantInfo_toConstantVal CL_natRecA).type) =
      SOME (pre, rest) ==>
    CL_Expr_stripPis (3 - 3 + 1) rest = SOME (idx, body) ==>
    CL_motiveLevelQ pre (3 - 3) body = SOME u ==>
    u = CL_Level_subst (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us (CL_Level_param CL_uN)
Proof
  simp [CL_natRecA_def, CL_ConstantInfo_toConstantVal_def, CL_natRecMotive_def,
        CL_natRecSucc_def, CL_natT_def, CL_BasisDSL_piI_def, CL_BasisDSL_pi_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_bv_def, CL_BasisDSL_cnst_def,
        CL_BasisDSL_u_def, CL_Expr_instantiateLevelParams_def, CL_Expr_stripPis_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def] >>
  rpt strip_tac >>
  gvs (natRec_stripPis @ [CL_Expr_stripPis_def, CL_motiveLevelQ_def,
       CL_Expr_getAppFn_def, CL_Expr_piResult_def, CL_List_getD_def,
       CL_Option_getD_def, oEL_def])
QED

fun natRec_flat th =
  if boolSyntax.is_forall (concl th) then natRec_flat (SPEC_ALL th)
  else if boolSyntax.is_imp (concl th) then natRec_flat (UNDISCH th)
  else th;

Theorem natRec_pinned_zero:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
  CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A CL_natZeroName psi =
    CL_Term_Term_const CL_Term_BConst_natZero []
Proof
  strip_tac >>
  `CL_natZeroName <> CL_ConstantInfo_name CL_natRecA` by EVAL_TAC >>
  simp [CL_Verify_acvalWith_ne] >>
  mp_tac (DISCH_ALL (Q.INST [`n` |-> `CL_natZeroName`, `ci` |-> `CL_natZeroA`,
       `t` |-> `CL_Term_Term_const CL_Term_BConst_natZero []`]
       (natRec_flat CL_Model_EnvModel_acval_pinned))) >>
  simp [] >> rpt (impl_tac >- EVAL_TAC) >> simp []
QED

Theorem natRec_pinned_succ:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
  CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A CL_natSuccName psi =
    CL_Term_Term_const CL_Term_BConst_natSucc []
Proof
  strip_tac >>
  `CL_natSuccName <> CL_ConstantInfo_name CL_natRecA` by EVAL_TAC >>
  simp [CL_Verify_acvalWith_ne] >>
  mp_tac (DISCH_ALL (Q.INST [`n` |-> `CL_natSuccName`, `ci` |-> `CL_natSuccA`,
       `t` |-> `CL_Term_Term_const CL_Term_BConst_natSucc []`]
       (natRec_flat CL_Model_EnvModel_acval_pinned))) >>
  simp [] >>
  impl_tac >- simp [CL_reservedBasisNames_def] >>
  impl_tac >| [
    simp [CL_Verify_pinnedStructT_def, CL_natSuccName_def,
          CL_natName_def, CL_natZeroName_def, CL_Str_11],
    impl_tac >| [simp [CL_pinnedInfo_def, CL_natSuccName_def,
      CL_natName_def, CL_natZeroName_def, CL_eqName_def, CL_eqReflName_def, CL_Str_11],
      simp []]]
QED

Theorem natRec_fit_major:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\
  LENGTH xs = 3 /\
  CL_Model_TeleFitPA L rho
    (CL_Term_Term_pi
      (CL_Model_natMotiveTy
        (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us))
      (CL_Term_Term_pi
        (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
        (CL_Term_Term_pi CL_Model_natStepTy
          (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
             (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))))) xs mid /\
  L.Mem (CL_Semantics_interp L rho maj) (CL_SetTheory_omega L) ==>
  ?restR.
    CL_Model_TeleFitPA L rho
      (CL_Term_Term_pi
        (CL_Model_natMotiveTy
          (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us))
        (CL_Term_Term_pi
          (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
          (CL_Term_Term_pi CL_Model_natStepTy
            (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))
      (xs ++ [maj]) restR /\
    !pre idx rest body u.
      CL_Expr_stripPis 3
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us
          (CL_ConstantInfo_toConstantVal CL_natRecA).type) = SOME (pre, rest) ==>
      CL_Expr_stripPis 1 rest = SOME (idx, body) ==>
      CL_motiveLevelQ pre 0 body = SOME u ==>
      L.Mem (CL_Semantics_interp L rho restR) (CL_SetTheory_univ L (CL_Level_eval phi u))
Proof
  strip_tac >>
  mp_tac (DISCH_ALL (Q.INST
    [`psi` |-> `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us`]
    (natRec_flat CL_Model_natRecFit_core))) >> simp [] >>
  disch_then (qx_choose_then `r` strip_assume_tac) >> qexists_tac `r` >> simp [] >>
  rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [] CL_Model_natRec_motiveLevel) >>
  disch_then SUBST1_TAC >> simp [CL_Level_eval_subst, CL_Level_eval_def]
QED

Theorem natRec_succ_ty_inst:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ CL_Model_EnvModel L env m /\
  CL_Model_EnvModel L <| consts := CL_natRecA :: env.consts; tables := env.tables |>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A) /\
  CL_Env_findQ env CL_natName = SOME CL_natI ==>
  CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
    <| consts := CL_natRecA :: env.consts; tables := env.tables |> phi 0
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natSuccA).levelParams usj
      (CL_ConstantInfo_toConstantVal CL_natSuccA).type) =
    SOME (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                          (CL_Term_Term_const CL_Term_BConst_nat []))
Proof
  strip_tac >>
  `CL_Model_AcvalParamsAt <| consts := CL_natRecA :: env.consts; tables := env.tables |>
      (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)`
    by fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  simp [CL_Model_denote_instLevels] >>
  mp_tac (DISCH_ALL (Q.INST [`c0` |-> `CL_natRecA`,
      `psi` |-> `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natSuccA).levelParams usj`]
      (natRec_flat CL_Model_denote_natSuccTy))) >>
  simp [natRec_name_distinct]
QED

(* Lean: ConLeche.Model.natRecZeroFit  Model_BasisBlocks.lean:1144 *)
Theorem CL_Model_natRecZeroFit:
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
             CL_Model_RecRuleFit L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               CL_Semantics_natRecZeroRule)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >>
  rewrite_tac [CL_Model_RecRuleFit_def] >> conj_tac
  >- simp [CL_Model_RecRuleLevels_of_plain, natRec_zero_row] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  simp [natRec_zero_row, natRec_find_tail, natRec_name_distinct] >>
  REWRITE_TAC [CL_natZeroA_def] >> strip_tac >> gvs [] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> disch_tac >>
  mp_tac (DISCH_ALL (Q.INST
    [`A` |-> `\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]`,
     `m2` |-> `CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
               (\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])`,
     `psi` |-> `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us`]
    (natRec_flat CL_Model_natRecTyRead))) >> simp [] >>
  disch_tac >> gvs [] >>
  rpt gen_tac >> rpt disch_tac >>
  `ps = []` by fs [CL_Model_RuleParamsRead_def] >> gvs [] >>
  conj_tac >- simp [natRec_fit_nil] >>
  rpt gen_tac >> rpt disch_tac >>
  fs [natRec_zero_row] >> gvs [] >>
  `!psi. CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
           (\phi0. CL_Term_Term_const CL_Term_BConst_natRec [phi0 CL_uN])
           CL_natZeroName psi = CL_Term_Term_const CL_Term_BConst_natZero []` by
    (gen_tac >> mp_tac (Q.INST
      [`A` |-> `\phi0. CL_Term_Term_const CL_Term_BConst_natRec [phi0 CL_uN]`]
      natRec_pinned_zero) >> simp []) >>
  simp [CL_Term_Term_mkAppN_def] >>
  irule natRec_fit_major >>
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_SetTheory_natzero_mem] >>
  qexists_tac `mid` >> simp []
QED

(* Lean: ConLeche.Model.natRecSuccFit  Model_BasisBlocks.lean:1185 *)
Theorem CL_Model_natRecSuccFit:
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
             CL_Model_RecRuleFit L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               CL_Semantics_natRecSuccRule)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >>
  rewrite_tac [CL_Model_RecRuleFit_def] >> conj_tac
  >- simp [CL_Model_RecRuleLevels_of_plain, natRec_succ_row] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  simp [natRec_succ_row, natRec_find_tail, natRec_name_distinct] >>
  REWRITE_TAC [CL_natSuccA_def] >> strip_tac >> gvs [] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> disch_tac >>
  mp_tac (DISCH_ALL (Q.INST
    [`A` |-> `\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]`,
     `m2` |-> `CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
               (\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN])`,
     `psi` |-> `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us`]
    (natRec_flat CL_Model_natRecTyRead))) >> simp [] >>
  disch_tac >> gvs [] >>
  mp_tac (Q.INST
    [`A` |-> `\psi. CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]`,
     `usj` |-> `[]`]
    natRec_succ_ty_inst) >> simp [CL_natSuccA_def, CL_ConstantInfo_toConstantVal_def] >>
  disch_tac >> gvs [] >>
  rpt gen_tac >> rpt disch_tac >>
  `ps = []` by fs [CL_Model_RuleParamsRead_def] >> gvs [] >>
  conj_tac >- simp [natRec_fit_nil] >>
  rpt gen_tac >> rpt disch_tac >>
  fs [natRec_succ_row] >>
  Cases_on `fs` >> fs [] >>
  `t = []` by (Cases_on `t` >> fs [] >> decide_tac) >> gvs [] >>
  fs [natRec_fit_cons, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  `!psi. CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
           (\phi0. CL_Term_Term_const CL_Term_BConst_natRec [phi0 CL_uN])
           CL_natSuccName psi = CL_Term_Term_const CL_Term_BConst_natSucc []` by
    (gen_tac >> mp_tac (Q.INST
      [`A` |-> `\phi0. CL_Term_Term_const CL_Term_BConst_natRec [phi0 CL_uN]`]
      natRec_pinned_succ) >> simp []) >>
  simp [CL_Term_Term_mkAppN_def] >>
  irule natRec_fit_major >>
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_SetModel_natSuccV_app, CL_SetTheory_natsucc_mem] >>
  qexists_tac `mid` >> simp []
QED
