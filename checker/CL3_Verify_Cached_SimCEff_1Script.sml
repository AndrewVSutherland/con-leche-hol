Theory CL3_Verify_Cached_SimCEff_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_ExprOpsC
  CLT3_Cached_StateC CLT_Kernel_CoreDefs CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.inst1M_spec  Verify_Cached_SimCEff.lean:53 *)
Theorem CL_Cached_inst1M_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(e:CL_Expr) (v:CL_Expr) (d:num).
       CL_Triple_CheckCM (CL_Cached_inst1M e v d) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_instantiate1 e v d))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_inst1M_def,
        CL_StateT_pure_apply, CL_Expr_instantiate1C_spec] >>
  rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Cached.instListRevM_spec  Verify_Cached_SimCEff.lean:58 *)
Theorem CL_Cached_instListRevM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(e:CL_Expr) (vs:CL_Expr list) (d:num).
       CL_Triple_CheckCM (CL_Cached_instListRevM e vs d) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_instantiateList e (REVERSE vs) d))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_instListRevM_def,
        CL_StateT_pure_apply, CL_Expr_instantiateRev_spec] >>
  rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Cached.abstractRangeM_spec  Verify_Cached_SimCEff.lean:63 *)
Theorem CL_Cached_abstractRangeM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(e:CL_Expr) (d:num) (k:num).
       CL_Triple_CheckCM (CL_Cached_abstractRangeM e d k) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_abstractRange e d k 0))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_abstractRangeM_def,
        CL_StateT_pure_apply, CL_Expr_abstractRangeC_spec] >>
  rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Cached.piResidualM_spec  Verify_Cached_SimCEff.lean:68 *)
Theorem CL_Cached_piResidualM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(e:CL_Expr) (args:CL_Expr list).
       CL_Triple_CheckCM (CL_Cached_piResidualM e args) (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ oo = CL_piResidual e args))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_piResidualM_def, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >>
  mp_tac (Q.SPECL [`e`, `args`] CL_Expr_piResidual_spec) >>
  Cases_on `CL_Expr_piResidual e args` >> Cases_on `CL_piResidual e args` >>
  simp [CL_Expr_OptEr_def]
QED
