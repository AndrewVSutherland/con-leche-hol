Theory CL3_Model_BasisEq_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Basis_Eq CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Verify_Denote_Pinned CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Semantics_EqTower_1 CL3_Model_RecRulesCons_1
  CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5
  CL3_Semantics_BasisRules_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_EnvPreds_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5
  CL3_Model_BasisEq_6 CL3_Model_BasisEq_7 CL3_Model_BasisEq_8 CL3_Model_BasisEq_9 CL3_Model_BasisEq_10
  CL3_Model_BasisEq_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem extendEqRec_static[local]:
  ~CL_natOpName (CL_ConstantInfo_name CL_eqRecA) /\
  CL_ConstantInfo_name CL_eqRecA <> CL_natName /\
  CL_ConstantInfo_name CL_eqRecA <> CL_natZeroName /\
  CL_ConstantInfo_name CL_eqRecA <> CL_natSuccName /\
  CL_eqName <> CL_ConstantInfo_name CL_eqRecA /\
  CL_eqRecA = CL_pinnedInfo (CL_ConstantInfo_name CL_eqRecA) /\
  CL_pinnedInfo CL_eqReflName = CL_eqReflA /\
  (!psi. CL_Verify_pinnedStructT (CL_ConstantInfo_name CL_eqRecA) psi = NONE) /\
  (CL_ConstantInfo_toConstantVal CL_eqRecA).levelParams = [CL_u1N; CL_uN]
Proof
  EVAL_TAC >> simp []
QED

Theorem extendEqRec_head[local]:
  CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
  CL_EnvWF <| consts := CL_eqRecA :: env.consts; tables := env.tables |> ==>
  CL_Model_ConsHead env CL_eqRecA CL_Semantics_eqRecValT
Proof
  rpt strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  simp [extendEqRec_static, CL_Semantics_eqRecValT_closed] >>
  simp [Once CL_Semantics_eqRecA_eq, CL_ConstantInfo_11] >>
  rpt strip_tac >> gvs [CL_Semantics_eqRecRule_def] >>
  qpat_x_assum `CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA` mp_tac >>
  simp [extendEqRec_static, CL_eqReflA_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.extendEqRec  Model_BasisEq.lean:1303 *)
Theorem CL_Model_extendEqRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
       CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
       (!(psi:CL_Name -> num). FST mp CL_eqName psi = CL_Semantics_eqValT psi) ==>
       (!(psi:CL_Name -> num). FST mp CL_eqReflName psi = CL_Semantics_eqReflValT psi) ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_eqRecA) = NONE ==>
       CL_EnvWF <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
            (CL_Model_EnvModel L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> (FST mp') /\
             CL_Model_EnvModelM L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> (FST mp')
               (SND mp')) /\
            FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_eqRecA) CL_Semantics_eqRecValT /\
            CL_Model_CoverRel L env <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |>
              (FST mp)
              (FST mp') /\
            (CL_Model_LfpCover L env (SND mp) ex ==>
             CL_Model_LfpCover L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> (SND mp')
               ex)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  disch_tac >> rpt strip_tac >>
  `!psi. CL_Verify_denote
      (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_eqRecA) CL_Semantics_eqRecValT)
      <| consts := CL_eqRecA :: env.consts; tables := env.tables |> psi 0
      (CL_ConstantInfo_toConstantVal CL_eqRecA).type = SOME (CL_Model_eqRecTy psi)`
    by (gen_tac >> qpat_assum `CL_SetTheory L` (fn st =>
         qpat_assum `CL_Model_EnvModel L env (FST mp) /\ _` (fn mdl =>
           irule (Q.SPECL [`CL_Semantics_eqRecValT`, `psi`]
             (MATCH_MP (Q.SPECL [`env`, `FST mp`]
               (MATCH_MP CL_Model_denote_eqRecA_type st)) (CONJUNCT1 mdl))))) >>
        simp []) >>
  qpat_assum `CL_SetTheory L` (fn st => qpat_assum `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` (fn mdl =>
    irule (Q.SPECL [`CL_eqRecA`, `CL_Semantics_eqRecValT`, `ex`, `ex`]
      (MATCH_MP (Q.SPECL [`env`, `mp`] (MATCH_MP CL_Model_coverA_cons st)) mdl)))) >>
  simp [SIMP_CONV (srw_ss()) [CL_eqRecA_def] ``CL_eqRecA = CL_ConstantInfo_indInfo cv caps``,
        SIMP_CONV (srw_ss()) [CL_eqRecA_def] ``CL_eqRecA = CL_ConstantInfo_ctorInfo cv nPc nFc iT``] >>
  qpat_assum `CL_SetTheory L` (fn st => qpat_assum `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` (fn mdl =>
    irule (Q.SPECL [`CL_eqRecA`, `CL_Semantics_eqRecValT`]
      (MATCH_MP (Q.SPECL [`env`, `mp`] (MATCH_MP CL_Model_declStep_preserves_of_basis_rec_cons st)) mdl)))) >>
  simp [extendEqRec_static, extendEqRec_head, SIMP_CONV (srw_ss()) [CL_eqRecA_def] ``CL_eqRecA = CL_ConstantInfo_defnInfo cv v hint``,
    SIMP_CONV (srw_ss()) [CL_eqRecA_def] ``CL_eqRecA = CL_ConstantInfo_axiomInfo cv``] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `CL_SetTheory L` (fn st => qpat_assum `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` (fn mdl =>
        irule (Q.SPECL [`CL_eqRecA`, `CL_Semantics_eqRecValT`,
            `(CL_ConstantInfo_toConstantVal CL_eqRecA)`, `5`, `4`, `T`, `[CL_Semantics_eqRecRule]`]
          (MATCH_MP (Q.SPECL [`env`, `mp`] (MATCH_MP CL_Model_recRules_cons_rec st)) mdl)))) >>
      simp [GSYM CL_Semantics_eqRecA_eq] >>
      metis_tac [CL_Model_eqRecLaw])
  >- (metis_tac [CL_Model_eqRecTy_wellDenoted])
  >- (metis_tac [CL_Model_eqRecRaTower_eq, CL_Model_eqRecRaTower_data])
  >- (rpt strip_tac >> irule CL_Model_eqRecValT_congr >> fs [])
  >- (metis_tac [CL_Model_eqRecRaTower_eq, CL_Model_eqRecRaTower_data])
QED
