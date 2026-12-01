Theory CL3_Model_Inductives_BlockAccRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Derive_LfpTuple
  CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift
  CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4
  CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_NestPosAcc_1
  CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_BlockAccRun_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_NoBVar_1
Libs intLib wordsLib


val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeRelA_accRel  Model_Inductives_BlockAccRun.lean:166 *)
Theorem CL_Model_holeRelA_accRel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rhop:num -> 'V) (ctx:CL_NestCtx).
          CL_NestCtx_hiAt ctx 0 = d.nP + d.k ==>
          LENGTH ctx.names = d.k ==>
          ctx.nP = d.nP ==>
          (!(t:num).
             t < d.k ==> LENGTH ((CL_Model_BlockData_toLfp d).ids t psi) = CL_List_getD ctx.nIdxs t 0) ==>
          (!(Deltaa:CL_Term_Term list).
             (!(X:num -> 'V).
                CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                  (CL_Model_BlockData_toLfp d).N
                  (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                  X ==>
                CL_Semantics_Sat L Deltaa
                  (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)) ==>
             CL_Model_HoleRelA L env m psi (CL_Model_BlockData_w d psi) ctx [] (CL_NestCtx_hiAt ctx 0)
               Deltaa
               (CL_Model_LfpDatum_accRel L (CL_Model_BlockData_toLfp d) psi rhop))))
Proof
  rpt strip_tac >>
  simp [CL_Model_HoleRelA_def, oEL_THM] >> rpt conj_tac
  >- (rw [CL_Model_LfpDatum_accRel_def] >> metis_tac [])
  >- (rw [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def] >>
      drule_then drule CL_Model_LfpDatum_accRel_agreeOff >>
      simp [CL_Model_BlockData_toLfp_def] >> disch_then irule >>
      fs [CL_Model_holeP_def] >> decide_tac)
  >- metis_tac [CL_Model_LfpDatum_accRel_symm]
  >- (disch_tac >>
      ‘CL_Model_HoleQ ctx [] (d.k + d.nP) =
       CL_Model_LfpDatum_MemberQ (CL_Model_BlockData_toLfp d) psi’ by
        (PURE_REWRITE_TAC [FUN_EQ_THM] >>
         mp_tac (Q.SPECL [‘d’, ‘psi’, ‘ctx’] CL_Model_holeQ_top_iff) >>
         fs []) >>
      qpat_x_assum ‘CL_Model_HoleQ _ _ _ = _’ (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      drule_then (qspec_then ‘CL_Model_BlockData_toLfp d’
        (qspecl_then [‘psi’, ‘rhop’] mp_tac)) CL_Model_LfpDatum_accRel_ptFree >>
      fs [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def])
  >- (rw [CL_Model_LfpDatum_accRel_def] >> metis_tac [])
QED
