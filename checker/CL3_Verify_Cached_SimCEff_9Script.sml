Theory CL3_Verify_Cached_SimCEff_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Cached_ExprOpsC CLT_Kernel_ExprOps
  CLT_Kernel_Env CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.instListM_spec  Verify_Cached_SimCEff.lean:333 *)
Theorem CL_Cached_instListM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(e:CL_Expr) (vs:CL_Expr list) (d:num).
       CL_Triple_CheckCM (CL_Cached_instListM e vs d) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_instantiateList e vs d))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_def] >>
  rpt gen_tac >> disch_tac >> ntac 4 gen_tac >>
  BETA_TAC >> disch_then SUBST1_TAC >> rpt gen_tac >>
  Cases_on `CL_Expr_bvarB e <= d` >-
    (simp [CL_Cached_instListM_def, CL_StateT_modifyGet_apply,
           CL_Cached_instantiateList_of_bvarB] >> strip_tac >> gvs []) >>
  Cases_on `FLOOKUP s0.instC (e,(vs,d))` >>
  simp [CL_Cached_instListM_def, CL_StateT_modifyGet_apply] >> strip_tac >> gvs []
  >- (conj_tac
      >- (drule_then (qspecl_then [`e`,`vs`,`d`] mp_tac) CL_Cached_CSOK_instC_insert >> simp []) >>
      simp [CL_Expr_instantiateListC_spec]) >>
  drule_then (qspecl_then [`e`,`vs`,`d`] mp_tac) CL_Cached_CSOK_instC_hit >> simp []
QED
