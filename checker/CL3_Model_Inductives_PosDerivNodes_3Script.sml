Theory CL3_Model_Inductives_PosDerivNodes_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.drop_stack  Model_Inductives_PosDerivNodes.lean:243 *)
Theorem CL_Model_drop_stack:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (prog:CL_NestHole list) (dep:num) (Deltaa:CL_Term_Term list).
          CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
          DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa =
            CL_Model_stackCtx L env m phi ctx prog Delta0 ==>
          DROP (dep - CL_NestCtx_hiAt ctx 0) Deltaa = Delta0))
Proof
  rpt strip_tac >>
  `dep - CL_NestCtx_hiAt ctx 0 =
     LENGTH prog + (dep - CL_NestCtx_hiAt ctx (LENGTH prog))`
    by (fs [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
  pop_assum (fn h => ONCE_REWRITE_TAC [h]) >>
  ONCE_REWRITE_TAC [GSYM DROP_DROP_T] >>
  simp [CL_Model_stackCtx_drop]
QED
