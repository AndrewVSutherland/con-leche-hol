Theory CL3_Verify_Cached_KnotC_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Kernel_FEnv CL_T3Triple CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20
  CL3_Verify_Cached_DiscC4_21 CL3_Verify_Cached_DiscC4_22 CL3_Verify_Cached_DiscC4_23
  CL3_Verify_Cached_DiscC4_24 CL3_Verify_Cached_DiscC4_25 CL3_Verify_Cached_DiscC4_26
  CL3_Verify_Cached_DiscC4_27 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3
  CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5 CL3_Verify_Cached_DiscC5_6 CL3_Verify_Cached_DiscC5_7
  CL3_Verify_Cached_DiscC5_8 CL3_Verify_Cached_DiscC5_9 CL3_Verify_Cached_DiscC5_10 CL3_Verify_Cached_DiscC5_11
  CL3_Verify_Cached_DiscC5_12 CL3_Verify_Cached_DiscC5_13 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_Cached_KnotC_1 CL3_Verify_Cached_KnotC_2 CL3_Verify_Cached_KnotC_3 CL3_Verify_Cached_KnotC_4
  CL3_Verify_Cached_KnotC_5 CL3_Verify_Cached_KnotC_6 CL3_Verify_Cached_KnotC_7 CL3_Verify_Cached_KnotC_8
  CL3_Verify_Cached_KnotC_9 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem knotC_fueled_ok[local]:
  (!mode eager env c d e.
     CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!mode eager env d e.
     CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!mode eager env d e.
     CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!mode eager env d a b.
     CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!mode eager env d e.
     CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
             CL_isDefEqCore_mono, CL_inferTypeIO_mono]
QED

Theorem knotC_defeqE_fueled[local]:
  (CL_fueledFns mode eager env).defeqE d a b =
  (CL_fueledFns mode T env).defeq d a b
Proof
  simp [FUN_EQ_THM, CL_fueledFns_def, CL_defeqE_def]
QED

Theorem knotC_defeqEI_suc[local]:
  CL_Cached_defeqEI mode fe eager (f + 1) d a b =
  CL_Cached_withEagerMemos eager (CL_Cached_defeqI mode fe T (f + 1) d a b)
Proof
  simp [GSYM ADD1, Once CL_Cached_defeqEI_def, Once CL_Cached_defeqI_def]
QED

Theorem knotC_sim_expr[local]:
  CL_FueledM_ok p /\
  CL_Triple_CheckCM c (\s. s = s0)
    (\v s'. CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v /\
            CL_Expr_WScoped d v) ==>
  CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d) c p
Proof
  strip_tac >>
  irule (Q.SPECL [`mode`, `eager`, `env`, `CL_Cached_RelEC d`,
                 `CL_Expr_WScoped d`]
           (INST_TYPE [``:'beta`` |-> ``:CL_Expr``]
                      CL_Cached_SimC_of_triple)) >>
  simp [CL_Cached_relEC_diag]
QED

Theorem knotC_defeq_body_spec[local]:
  !mode eager env f.
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    CL_Cached_BodySpecB mode eager env (CL_Cached_defeqBodyI mode (CL_mkFEnv env) eager f)
      (CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env)
Proof
  REWRITE_TAC [CL_Cached_BodySpecB_def] >> ACCEPT_TAC CL_Cached_defeqBodyC_spec
QED

(* Lean: ConLeche.Cached.ssimC_all  Verify_Cached_KnotC.lean:302 *)
Theorem CL_Cached_ssimC_all:
  !(env:CL_Env). CL_EnvWF env ==> (!(f:num) (eager:bool). CL_Cached_SSimC CL_CheckMode_verified eager env f)
Proof
  gen_tac >> disch_tac >> Induct_on `f` >- simp [CL_Cached_ssimC_zero] >>
  simp [ADD1, CL_Cached_SSimC_def, CL_Cached_RelC_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs []
  >- (irule knotC_sim_expr >> simp [knotC_fueled_ok] >>
      irule CL_Cached_whnfCoreI_spec >> simp [] >>
      irule CL_Cached_whnfCoreBodyC_spec >> simp [])
  >- (irule knotC_sim_expr >> simp [knotC_fueled_ok] >>
      irule CL_Cached_memoEI_whnf_spec >> simp [] >>
      irule CL_Cached_whnfBodyC_spec >> simp [])
  >- (irule knotC_sim_expr >> simp [knotC_fueled_ok] >>
      irule CL_Cached_memoEI_infer_spec >> simp [] >>
      irule CL_Cached_inferBodyC_spec >> simp [])
  >- (irule CL_Cached_SimC_of_tripleVC >> simp [knotC_fueled_ok] >>
      irule CL_Cached_memoBI_defeq_spec >> simp [] >>
      irule knotC_defeq_body_spec >> simp [])
  >- (simp [knotC_defeqE_fueled, knotC_defeqEI_suc] >>
      irule CL_Cached_SimC_eagerMemos >> simp [knotC_fueled_ok] >>
      rpt strip_tac >>
      irule CL_Cached_SimC_of_tripleVC >> simp [knotC_fueled_ok] >>
      irule CL_Cached_memoBI_defeq_spec >> simp [] >>
      irule knotC_defeq_body_spec >> simp [])
  >- (irule knotC_sim_expr >> simp [knotC_fueled_ok] >>
      irule CL_Cached_memoEI_inferIO_spec >> simp [] >>
      irule CL_Cached_inferBodyIOC_spec >> simp [])
QED

(* Lean: ConLeche.Cached.ssimC  Verify_Cached_KnotC.lean:348 *)
Theorem CL_Cached_ssimC:
  !(eager:bool) (env:CL_Env). CL_EnvWF env ==> (!(f:num). CL_Cached_SSimC CL_CheckMode_verified eager env f)
Proof
  metis_tac [CL_Cached_ssimC_all]
QED
