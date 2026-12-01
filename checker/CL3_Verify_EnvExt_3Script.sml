Theory CL3_Verify_EnvExt_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CLT3_Kernel_CheckerBase CL3_Kernel_CheckerBase_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1 CL3_Verify_EnvExt_Reads_1
  CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5
  CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3 CL3_Verify_EnvExt_Whnf_1
  CL3_Verify_EnvExt_Whnf_2 CL3_Verify_EnvExt_Whnf_3 CL3_Verify_EnvExt_Whnf_4 CL3_Verify_EnvExt_Whnf_5
  CL3_Verify_EnvExt_1 CL3_Verify_EnvExt_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.knot_ext  Verify_EnvExt.lean:478 *)
Theorem CL_Verify_knot_ext:
  !(env1:CL_Env) (env2:CL_Env) (mode:CL_CheckMode).
    CL_Verify_EnvExt env1 env2 ==>
    (!(fuel:num) (eager:bool).
       CL_Verify_KR env1 (CL_pureFns mode eager env2 fuel) (CL_pureFns mode eager env1 fuel))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `fuel`
  >- simp [CL_Verify_KR_def, CL_pureFns_def, CL_coreKnot_CheckM_def,
           CL_Verify_Rel_err]
  >> pop_assum (assume_tac o REWRITE_RULE [CL_pureFns_def])
  >> simp [CL_Verify_KR_def, CL_pureFns_def, CL_coreKnot_CheckM_def,
           CL_whnfBody_CheckM_def]
  >> gen_tac >> rpt conj_tac >> rpt strip_tac
  >| [irule CL_Verify_whnfCoreBody_rel,
      irule CL_Verify_whnfLoop_rel,
      irule CL_Verify_inferBody_rel,
      irule CL_Verify_inferBodyIO_rel,
      irule CL_Verify_defeqBody_rel,
      irule CL_Verify_defeqBody_rel]
  >> simp []
QED

Theorem fueled_whnf_rel[local]:
  !env1 env2 FF i e.
    CL_Verify_EnvExt env1 env2 ==> CL_Verify_Res env1 e ==>
    CL_Verify_Rel (CL_Verify_Res env1)
      ((CL_fueledOps CL_CheckMode_verified FF).whnf env2 i e)
      ((CL_fueledOps CL_CheckMode_verified FF).whnf env1 i e)
Proof
  rpt gen_tac >> disch_tac
  >> drule (Q.SPEC `env1` CL_Verify_knot_ext
            |> Q.SPEC `env2` |> Q.SPEC `CL_CheckMode_verified`)
  >> disch_then (qspecl_then [`FF`, `F`] mp_tac)
  >> simp [CL_Verify_KR_def, CL_fueledOps_def, CL_whnf_def]
QED

(* Lean: ConLeche.Verify.whnfTelescope_ext  Verify_EnvExt.lean:504 *)
Theorem CL_Verify_whnfTelescope_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(FF:num) (n:num) (i:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_whnfTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env2 i n e =
         CL_whnfTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env1 i n e)
Proof
  rpt gen_tac >> disch_tac >> Induct_on `n`
  >> rpt gen_tac >> disch_tac
  >> qpat_assum `CL_Verify_EnvExt env1 env2` (fn hx =>
       qpat_assum `CL_Verify_Res env1 e` (fn he =>
         strip_assume_tac (REWRITE_RULE [CL_Verify_Rel_def]
           (MP (MP (Q.SPECL [`env1`, `env2`, `FF`, `i`, `e`] fueled_whnf_rel) hx) he))))
  >> asm_simp_tac (srw_ss()) [CL_whnfTelescope_CheckM_def]
  >> Cases_on `(CL_fueledOps CL_CheckMode_verified FF).whnf env1 i e`
  >> fs [CL_Except_bind_simps]
  >> rename1 `_ = CL_Except_ok w`
  >> Cases_on `w` >> gvs [CL_Verify_res_forall]
  >> AP_THM_TAC >> AP_TERM_TAC
  >> first_x_assum irule >> irule CL_Verify_res_open >> gvs []
QED
