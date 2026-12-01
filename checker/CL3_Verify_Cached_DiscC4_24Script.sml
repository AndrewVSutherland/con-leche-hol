Theory CL3_Verify_Cached_DiscC4_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Cached_ExprOpsC CLT_Kernel_ExprOps CL3_Verify_Cached_OpsC_1
  CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
  CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9
  CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
  CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17
  CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20
  CL3_Verify_Cached_DiscC4_21 CL3_Verify_Cached_DiscC4_22 CL3_Verify_Cached_DiscC4_23
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.projGuardRowsC_some  Verify_Cached_DiscC4.lean:1146 *)
Theorem CL_Cached_projGuardRowsC_some:
  !(nP:num) (idx:num) (cty:CL_Expr) (r:CL_Expr) (fvs:CL_Expr list).
    CL_openPisAtFvars nP cty 0 = SOME (fvs, r) ==>
    CL_projGuardRowsC nP idx cty = CL_projGuardRowsGo idx nP r
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `CL_openPisRawGoC [] nP cty 0` >>
  TRY (PairCases_on `x`) >>
  qspecl_then [`nP`, `cty`, `0`] mp_tac CL_Cached_openPisAtFvarsC_eq >>
  fs[CL_openPisAtFvarsC_def, CL_openPisAtFvarsGoC_def,
     CL_projGuardRowsC_def, CL_Expr_instantiateListC_spec] >>
  strip_tac >>
  Cases_on `CL_projGuardFastC idx 0 x2` >>
  gvs[CL_Cached_projGuardRowsGoC_eq] >>
  `!a. MEM a x1 ==> ?k t. a = CL_Expr_fvar k t` by
    (drule (SIMP_RULE (srw_ss()) []
       (Q.SPEC `[]` CL_Cached_openPisRawGoC_fvars)) >> simp[]) >>
  drule CL_Cached_projGuardFastC_rows >>
  disch_then (qspecl_then [`idx`, `0`, `nP`, `x2`] mp_tac) >>
  disch_then drule >> simp[]
QED
