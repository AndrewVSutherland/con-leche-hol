Theory CL3_Model_AxiomPin_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_EnvWF CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Level
  CL_Verify_EnvWF_1 CLT3_Kernel_Error CLT_Semantics_Interp CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names CL_Kernel_Expr_2 CL_Kernel_Name_1
  CLT_Kernel_Level CLT_Verify_Denote CL3_Kernel_StdAxioms_1 CL3_Kernel_TrustAxioms_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Harvest_1
  CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6
  CL3_Model_Harvest_7 CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_TypeChecker_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_AxiomPin_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem trustCompiler_pin_readings:
  !env cv.
    CL_trustCompilerOk env cv ==>
      cv.type = CL_Expr_const CL_trueName [] /\
      (?ciT. CL_Env_findQ env CL_trueName = SOME ciT /\
             (CL_ConstantInfo_toConstantVal ciT).levelParams = []) /\
      (?ciTi. CL_Env_findQ env CL_trueIntroName = SOME ciTi /\
              (CL_ConstantInfo_toConstantVal ciTi).levelParams = [] /\
              (CL_ConstantInfo_toConstantVal ciTi).type = CL_Expr_const CL_trueName [])
Proof
  rpt gen_tac >> simp [CL_trustCompilerOk_def] >> strip_tac >>
  rpt conj_tac
  >- fs [CL_ConstantVal_matchesPin_def, CL_trustCompilerA_def]
  >- (Cases_on `CL_Env_findQ env CL_trueName` >> fs [] >>
      Cases_on `x` >> fs [CL_ConstantInfo_toConstantVal_def,
        CL_ConstantVal_matchesPin_def, CL_trueCvA_def])
  >- (Cases_on `CL_Env_findQ env CL_trueIntroName` >> fs [] >>
      Cases_on `x` >> fs [CL_ConstantInfo_toConstantVal_def] >>
      Cases_on `n` >> fs [] >> Cases_on `n0` >>
      fs [CL_ConstantVal_matchesPin_def, CL_trueIntroCvA_def])
QED

Theorem trustCompiler_not_reserved:
  ~MEM CL_trustCompilerName CL_reservedBasisNames /\
  ~MEM CL_trustCompilerName CL_reduceOpNames
Proof
  simp [CL_reservedBasisNames_def, CL_reduceOpNames_def,
    CL_trustCompilerName_def, CL_reduceNatName_def, CL_reduceBoolName_def,
    CL_eqName_def, CL_eqReflName_def, CL_natName_def, CL_natZeroName_def,
    CL_natSuccName_def, CL_emptyName_def, CL_falseName_def, CL_quotName_def,
    CL_quotMkName_def, CL_quotLiftName_def, CL_quotIndName_def,
    CL_quotSoundName_def, CL_Str_11]
QED

(* Lean: ConLeche.Model.axiomTrustCompiler  Model_AxiomPin.lean:69 *)
Theorem CL_Model_axiomTrustCompiler:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (type':CL_Expr).
          ~CL_natOpName cv.name ==>
          CL_Semantics_ConstantValRun FF env cv type' ==>
          CL_EnvWF
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |> ==>
          cv.name = CL_trustCompilerName ==>
          CL_trustCompilerOk env
            (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ==>
          CL_Model_CoverStepLeaf L env mp
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |>
            cv.name
            (CL_Model_SemPropType L (FST mp) env cv.type)))
Proof
  rpt strip_tac >>
  drule trustCompiler_pin_readings >> simp [] >> strip_tac >>
  `CL_ConstantInfo_name ciTi = CL_trueIntroName` by metis_tac [CL_Env_findQ_name] >>
  `MEM ciTi env.consts` by metis_tac [CL_Env_findQ_mem] >>
  mp_tac (REWRITE_RULE [AND_IMP_INTRO] (DISCH_ALL
    (Q.SPECL [`cv`, `type'`, `\psi. FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) CL_trueIntroName psi`]
      (UNDISCH (Q.SPECL [`env`, `FF`, `mp`]
        (UNDISCH (Q.SPEC `L` CL_Model_harvestAxiom))))))) >>
  asm_simp_tac (srw_ss()) [trustCompiler_not_reserved] >>
  impl_tac >| [ALL_TAC, simp []] >>
  rpt conj_tac
  >- fs [CL_Model_EnvModel_def]
  >- (rpt gen_tac >> disch_tac >>
      fs [CL_Model_EnvModel_def] >>
      qpat_x_assum `!n ci. _` (qspecl_then [`CL_trueIntroName`, `ciTi`] mp_tac) >>
      asm_simp_tac (srw_ss()) [])
  >- fs [CL_Model_EnvModel_def]
  >- (rpt gen_tac >> disch_tac >>
      `CL_Verify_denote (FST mp) env psi 0 (CL_Expr_const CL_trueName []) =
         SOME (FST mp CL_trueName psi)` by
        (irule CL_Model_denote_levelless_const >> qexists_tac `ciT` >> simp []) >>
      fs [CL_Model_EnvModelM_def] >>
      qpat_x_assum `!c. MEM c env.consts ==> !psi ta. _ ==> !rho. L.Mem _ _`
        (qspec_then `ciTi` mp_tac) >>
      asm_simp_tac (srw_ss()) [])
QED
