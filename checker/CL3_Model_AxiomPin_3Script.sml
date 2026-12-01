Theory CL3_Model_AxiomPin_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_EnvWF CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_StdAxioms
  CLT_Semantics_WellDenoted CLT_Kernel_Basis_Names CL_Semantics_WellDenoted_1 CL_Kernel_Name_1
  CLT_Verify_EnvPreds CLT_Verify_Denote CL3_Kernel_StdAxioms_1 CL3_Kernel_TrustAxioms_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Harvest_1
  CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6
  CL3_Model_Harvest_7 CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Verify_OfReducePin_1
  CL3_Verify_StdAxiomPin_1 CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4
  CL3_Model_AxiomMem_5 CL3_Model_AxiomMem_6 CL3_Model_AxiomMem_7 CL3_Model_AxiomMem_8 CL3_Model_AxiomMem_9
  CL3_Model_AxiomMem_10 CL3_Model_AxiomPin_1 CL3_Model_AxiomPin_2
  CLT_Verify_Denote_VClosed CLT_Kernel_Basis_Builder CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem axiomStd_not_reserved:
  ~MEM CL_propextName CL_reservedBasisNames /\
  ~MEM CL_choiceName CL_reservedBasisNames /\
  ~MEM CL_propextName CL_reduceOpNames /\
  ~MEM CL_choiceName CL_reduceOpNames
Proof
  simp [CL_reservedBasisNames_def, CL_reduceOpNames_def,
        CL_propextName_def, CL_choiceName_def, CL_reduceNatName_def,
        CL_reduceBoolName_def, CL_eqName_def, CL_eqReflName_def,
        CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
        CL_emptyName_def, CL_falseName_def, CL_quotName_def,
        CL_quotMkName_def, CL_quotLiftName_def, CL_quotIndName_def,
        CL_quotSoundName_def, CL_Str_11]
QED

(* Lean: ConLeche.Model.axiomStd  Model_AxiomPin.lean:160 *)
Theorem CL_Model_axiomStd:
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
          CL_stdAxiomOk env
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
  `type' = cv.type` by fs [CL_Semantics_ConstantValRun_def] >>
  Cases_on `cv.name = CL_propextName`
  >- (qpat_assum `CL_SetTheory L` (fn hL =>
        qspecl_then [`env`, `FF`, `mp`] mp_tac
          (MATCH_MP CL_Model_harvestAxiom hL)) >>
      impl_tac >- simp [] >>
      disch_then (qspecl_then [`cv`, `type'`,
        `\psi:CL_Name -> num. CL_Term_Term_const CL_Term_BConst_propext []`] mp_tac) >>
      simp [axiomStd_not_reserved, CL_Term_Term_Closed_def,
            CL_Term_Term_bvarsBelow_def, CL_Semantics_WellDenoted_def] >>
      disch_then irule >>
      rpt strip_tac >>
      qpat_assum `CL_SetTheory L` (fn hL =>
        qspecl_then [`env`, `mp`] mp_tac (MATCH_MP CL_Model_propext_mem hL)) >>
      impl_tac >- simp [] >>
      disch_then (qspec_then `<|name := cv.name; levelParams := cv.levelParams;
                                 type := type'|> : CL_ConstantVal` mp_tac) >>
      simp [] >> metis_tac []) >>
  Cases_on `cv.name = CL_choiceName`
  >- (`cv.levelParams = [CL_uN]` by
       (qpat_x_assum `CL_stdAxiomOk _ _` mp_tac >>
        simp [CL_stdAxiomOk_def, CL_ConstantVal_matchesPin_def,
              CL_choiceA_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def,
              CL_uN_def, CL_choiceName_def, CL_propextName_def]) >>
      qpat_assum `CL_SetTheory L` (fn hL =>
        qspecl_then [`env`, `FF`, `mp`] mp_tac
          (MATCH_MP CL_Model_harvestAxiom hL)) >>
      impl_tac >- simp [] >>
      disch_then (qspecl_then [`cv`, `type'`,
        `\psi:CL_Name -> num. CL_Term_Term_const CL_Term_BConst_choice [psi CL_uN]`] mp_tac) >>
      simp [axiomStd_not_reserved, CL_Term_Term_Closed_def,
            CL_Term_Term_bvarsBelow_def, CL_Semantics_WellDenoted_def] >>
      disch_then irule >>
      rpt strip_tac >>
      qpat_assum `CL_SetTheory L` (fn hL =>
        qspecl_then [`env`, `mp`] mp_tac (MATCH_MP CL_Model_choice_mem hL)) >>
      impl_tac >- simp [] >>
      disch_then (qspec_then `<|name := cv.name; levelParams := cv.levelParams;
                                 type := type'|> : CL_ConstantVal` mp_tac) >>
      simp [] >> metis_tac []) >>
  fs [CL_stdAxiomOk_def]
QED
