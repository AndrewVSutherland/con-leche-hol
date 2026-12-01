Theory CL3_Model_AxiomReduce_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_EnvWF CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Semantics_WellDenoted_1
  CLT_Semantics_WellDenoted CL_Kernel_Name_1 CL3_Kernel_TrustAxioms_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Harvest_1 CL3_Model_Harvest_2
  CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7
  CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Model_AxiomReduce_1
  CL3_Model_AxiomReduce_2 CL_EvalLemmas CLT_Verify_Denote_VClosed
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.axiomOfReduce  Model_AxiomReduce.lean:247 *)
Theorem CL_Model_axiomOfReduce:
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
          cv.name = CL_ofReduceNatName \/ cv.name = CL_ofReduceBoolName ==>
          CL_ofReduceAxOk env
            (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ==>
          CL_Model_CoverStepLeaf L env mp
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |>
            cv.name
            (CL_Model_SemPropType L (FST mp) env cv.type)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!n. n = CL_ofReduceNatName \/ n = CL_ofReduceBoolName ==>
       ~MEM n CL_reservedBasisNames /\ ~MEM n CL_reduceOpNames` by
    (rw [] >>
     simp [CL_reservedBasisNames_def, CL_reduceOpNames_def,
           CL_ofReduceNatName_def, CL_ofReduceBoolName_def,
           CL_reduceNatName_def, CL_reduceBoolName_def,
           CL_eqName_def, CL_eqReflName_def, CL_natName_def,
           CL_natZeroName_def, CL_natSuccName_def, CL_emptyName_def,
           CL_falseName_def, CL_quotName_def, CL_quotMkName_def,
           CL_quotLiftName_def, CL_quotIndName_def, CL_quotSoundName_def,
           CL_Str_11] >> EVAL_TAC) >>
  `~MEM cv.name CL_reservedBasisNames /\ ~MEM cv.name CL_reduceOpNames` by
    metis_tac [] >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 type' = SOME ta ==>
            !rho. L.Mem (CL_Semantics_interp L rho CL_Term_Term_prf)
                        (CL_Semantics_interp L rho ta)` by
    (mp_tac (Q.ISPEC `L:'V CL_SetTheory_ops` CL_Model_ofReduce_mem) >>
     impl_tac >- (asm_rewrite_tac []) >>
     disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
     impl_tac >- (asm_rewrite_tac []) >>
     disch_then (qspec_then
       `<| name := cv.name; levelParams := cv.levelParams; type := type' |> : CL_ConstantVal`
       mp_tac) >>
     simp []) >>
  mp_tac (Q.ISPEC `L:'V CL_SetTheory_ops` CL_Model_harvestAxiom) >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qspecl_then [`env`, `FF`, `mp`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qspecl_then [`cv`, `type'`, `\psi. CL_Term_Term_prf`] mp_tac) >>
  fs [CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def,
      CL_Semantics_WellDenoted_prf] >>
  (impl_tac >- (first_assum ACCEPT_TAC) >> simp [])
QED
