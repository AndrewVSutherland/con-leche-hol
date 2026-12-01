Theory CL3_Model_Harvest_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Verify_Denote CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_DeclRun_1
  CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5
  CL3_Model_Harvest_6 CL3_Model_Harvest_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.harvestAxiom  Model_Harvest.lean:1069 *)
Theorem CL_Model_harvestAxiom:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (type':CL_Expr) (A:(CL_Name -> num) -> CL_Term_Term).
          ~CL_natOpName cv.name ==>
          CL_Semantics_ConstantValRun FF env cv type' ==>
          CL_EnvWF
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |> ==>
          ~MEM cv.name CL_reservedBasisNames ==>
          (!(psi:CL_Name -> num). CL_Term_Term_Closed (A psi)) ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p cv.levelParams ==> psi1 p = psi2 p) ==> A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 type' = SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          ~MEM cv.name CL_reduceOpNames ==>
          CL_Model_CoverStepLeaf L env mp
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |>
            cv.name
            (CL_Model_SemPropType L (FST mp) env cv.type)))
Proof
  rpt strip_tac >>
  simp [CL_Model_CoverStepLeaf_def] >>
  mp_tac (Q.SPECL [`cv`, `type'`, `A`]
    (UNDISCH (Q.SPECL [`env`, `FF`, `mp`]
      (UNDISCH (Q.SPEC `L` CL_Model_harvestAxiomAt))))) >>
  impl_tac >- (asm_simp_tac bool_ss []) >>
  metis_tac []
QED
