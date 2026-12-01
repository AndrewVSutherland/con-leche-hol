Theory CL3_Verify_InferLemmas_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Core
  CLT3_Kernel_CoreDefs CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnf_proj_inv  Verify_InferLemmas.lean:520 *)
Theorem CL_whnf_proj_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr) (e':CL_Expr) (c:bool).
    CL_whnfCore mode eager env (fuel + 1) d (CL_Expr_proj sn i e) c = CL_Except_ok e' ==>
    (?(e2:CL_Expr).
       (c /\ CL_whnfCore mode eager env fuel d e T = CL_Except_ok e2 \/
        ~c /\ CL_whnf mode eager env fuel d e = CL_Except_ok e2) /\
       (e' = CL_Expr_proj sn i e \/
        (?(m:CL_Expr).
           CL_reduceProjCoreFueled mode eager env fuel d sn i e2 = CL_Except_ok (SOME m) /\
           CL_whnfCore mode eager env fuel d m c = CL_Except_ok e')))
Proof
  rpt gen_tac >> Cases_on ‘c’ >>
  simp [Once CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def,
        CL_whnfCore_def, CL_whnf_def, GSYM CL_reduceProjCoreFueled_def,
        CL_Except_bind_ok] >>
  strip_tac >>
  rename1 ‘CL_reduceProjCoreFueled _ _ _ _ _ _ _ scrut = CL_Except_ok res’ >>
  qexists_tac ‘scrut’ >> Cases_on ‘res’ >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.projCertAt_verified_inv  Verify_InferLemmas.lean:571 *)
Theorem CL_projCertAt_verified_inv:
  !(env:CL_Env) (c:CL_Name) (args:CL_Expr list).
    CL_projCertAt env (CL_CheckMode_verifiedChecks CL_CheckMode_verified) c args ==>
    (?(cvC:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvC nP nF TT) /\ CL_teleArityOk cvC.type args)
Proof
  rpt gen_tac >>
  Cases_on ‘CL_Env_findQ env c’ >>
  simp [CL_projCertAt_def, CL_CheckMode_verifiedChecks_def, CL_projCert_def] >>
  Cases_on ‘x’ >> simp [CL_projCertAt_def, CL_CheckMode_verifiedChecks_def, CL_projCert_def]
QED
