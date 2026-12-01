Theory CL3_Model_BasisQuot_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Basis
  CLT_Kernel_Basis_Builder CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CLT_SetModel_Value CLT_Kernel_Level CL_SetTheory_Derive_Graphs_1 CLT_Term_Subst CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_EnvPreds CLT_Verify_Denote CL3_Semantics_BasisRules_1
  CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Canonical proofs stay canonical through application. Folding the spine
   handles all five applications without inverting either telescope fit. *)
Theorem quotInd_mkAppN_interp_pt:
  !L (rho:num -> 'V) args f.
    CL_SetTheory L /\ CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) = CL_SetTheory_pt L
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [CL_Semantics_interp_def, CL_SetTheory_app_pt]
QED

Theorem quotInd_mkAppN_wellDenoted_pt:
  !L (rho:num -> 'V) args f.
    CL_SetTheory L /\ CL_Semantics_WellDenoted L rho f /\
    CL_Semantics_interp L rho f = CL_SetTheory_pt L /\
    (!a. MEM a args ==> CL_Semantics_WellDenoted L rho a) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args)
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >>
  qpat_x_assum ‘!f. _ ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f _)’ irule >>
  drule_then (qspecl_then [‘rho’, ‘f’, ‘h’] mp_tac) CL_Model_WellDenoted_app_pt >>
  simp [] >> metis_tac []
QED

Theorem quotInd_fire[simp]:
  CL_Semantics_quotIndRule.fire = CL_RecRuleFire_levels [CL_Level_param CL_uN]
Proof
  simp [CL_Semantics_quotIndRule_def]
QED

(* Lean: ConLeche.Model.quotIndLaw  Model_BasisQuot.lean:1152 *)
Theorem CL_Model_quotIndLaw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleLaw L <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_name CL_quotIndA)
               (CL_ConstantInfo_toConstantVal CL_quotIndA)
               4
               4
               F
               CL_Semantics_quotIndRule)))
Proof
  rpt strip_tac >> SIMP_TAC (srw_ss()) [CL_Model_RecRuleLaw_def] >> rpt conj_tac
  >- (
    rpt strip_tac >>
    qexists_tac ‘CL_Model_quotIndRa
      (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us CL_uN)’ >>
    conj_tac
    >- (
      ‘CL_Model_AcvalParamsAt <| consts := CL_quotIndA :: env.consts; tables := env.tables |> m2’
        by fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
      qpat_x_assum ‘CL_Model_AcvalParamsAt _ _’
        (fn th => PURE_REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels th]) >>
      qpat_x_assum ‘m2 = _’ SUBST1_TAC >>
      drule_then (qspecl_then [‘env’, ‘m’] mp_tac) CL_Model_denote_quotInd_rhs >>
      simp [] >>
      disch_then (qspecl_then [‘\psi. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]’,
        ‘q’, ‘x’, ‘CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us’]
        mp_tac) >> simp []) >>
    conj_tac
    >- simp [CL_Model_quotIndRa_wellDenoted] >>
    rpt strip_tac
    >- (
      qpat_x_assum ‘m2 = _’ SUBST1_TAC >>
      simp [CL_Verify_acvalWith_self, CL_Semantics_interp_def, CL_SetModel_bval_def,
        quotInd_mkAppN_interp_pt, CL_Model_quotIndRa_interp]) >>
    irule quotInd_mkAppN_wellDenoted_pt >>
    simp [CL_Model_quotIndRa_wellDenoted, CL_Model_quotIndRa_interp, MEM_APPEND] >>
    metis_tac [MEM_TAKE, MEM_DROP_IMP])
  >- metis_tac [CL_Model_quotIndExtra]
  >- metis_tac [CL_Model_quotIndFit]
QED
