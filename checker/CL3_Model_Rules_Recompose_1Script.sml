Theory CL3_Model_Rules_Recompose_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Model_Rules_IORel CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_SetTheory_Derive_Pt
  CL_Model_CtxOkKit_1 CLT_Kernel_Expr CLT_Kernel_Name CL_Model_Rules_Sound_1 CLT_Semantics_Interp
  CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Model_Rules_Motive CLT_Kernel_ExprOps CLT_Semantics_Sat
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Rules_Rel CLT_Kernel_CoreDefs CLT_Model_Currency
  CLT_Verify_Shift CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Model_ClaimsIO_1 CL3_Kernel_TypeChecker_1
  CL3_Model_Claims_1 CL3_Verify_Rules_Bridge_1 CL3_Kernel_CoreIO_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun red_claim_tac claim_def bridge =
    rw [claim_def] >>
    `CL_Model_Rules_RedSem L env m phi d e e'` by
      metis_tac [bridge, CL_Model_Rules_red_sound] >>
    fs [CL_Model_Rules_RedSem_def, CL_Model_Rules_Frame_def] >>
    metis_tac [CL_Model_CtxOk_toS, CL_Model_CtxOk_leavesGr, SOME_11];
(* Lean: ConLeche.Model.Rules.checkSoundAtP5  Model_Rules_Recompose.lean:45 *)
Theorem CL_Model_Rules_checkSoundAtP5:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_Rules_RulesInputs L env m phi ==>
       (!(fuel:num).
          CL_Model_WhnfCoreClaim L env m phi fuel /\
          CL_Model_WhnfClaim L env m phi fuel /\
          CL_Model_DefEqClaim L env m phi fuel /\
          CL_Model_InferClaim L env m phi fuel /\
          CL_Model_InferClaimIO L env m phi fuel))
Proof
  rpt (gen_tac ORELSE disch_tac) >> rpt conj_tac
  >- red_claim_tac CL_Model_WhnfCoreClaim_def CL_Rules_whnfCore_bridge
  >- red_claim_tac CL_Model_WhnfClaim_def CL_Rules_whnf_bridge
  >- (rw [CL_Model_DefEqClaim_def] >>
      `CL_Model_Rules_DefEqSem L env m phi d a b` by
        metis_tac [CL_Rules_isDefEqCore_bridge, CL_Model_Rules_defeq_sound] >>
      fs [CL_Model_Rules_DefEqSem_def, CL_Model_Rules_Frame_def] >>
      metis_tac [CL_Model_CtxOk_toS, CL_Model_CtxOk_leavesGr])
  >- (rw [CL_Model_InferClaim_def] >>
      `CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d e t` by
        metis_tac [CL_Rules_inferTypeCore_bridge, CL_Model_Rules_infer_sound] >>
      fs [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def,
          CL_Model_Rules_Frame_def] >>
      metis_tac [CL_Model_CtxOk_toS, CL_Model_CtxOk_leavesGr, SOME_11])
  >- (rw [CL_Model_InferClaimIO_def] >>
      `CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_io d e t` by
        metis_tac [CL_Rules_inferTypeCoreIO_bridge, CL_Model_Rules_infer_sound] >>
      fs [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemIO_def,
          CL_Model_Rules_Frame_def] >>
      metis_tac [CL_Model_CtxOk_toS, CL_Model_CtxOk_leavesGr, SOME_11,
                 CL_Model_Rules_IORelN_def])
QED

(* Lean: ConLeche.Model.Rules.checkSoundAt  Model_Rules_Recompose.lean:91 *)
Theorem CL_Model_Rules_checkSoundAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_Rules_RulesInputs L env m phi ==>
       (!(fuel:num).
          CL_Model_WhnfCoreClaim L env m phi fuel /\
          CL_Model_WhnfClaim L env m phi fuel /\
          CL_Model_DefEqClaim L env m phi fuel /\
          CL_Model_InferClaim L env m phi fuel))
Proof
  metis_tac [CL_Model_Rules_checkSoundAtP5]
QED
