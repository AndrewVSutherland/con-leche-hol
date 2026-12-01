Theory CL3_Verify_Cached_DiscC4_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CL_Kernel_CoreDefs_1 CL_Verify_LooseBVar_1 CL_Kernel_ExprOps_1 CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Cached_ExprOpsC_1 CL3_Cached_ExprOpsC_2 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
  CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20
  CL3_Verify_Cached_DiscC4_21 CL3_Verify_Cached_DiscC4_22
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.projGuardRowsGoC_eq  Verify_Cached_DiscC4.lean:929 *)
Theorem CL_Cached_projGuardRowsGoC_eq:
  !(k:num) (d:num) (e:CL_Expr). CL_projGuardRowsGoC k d e = CL_projGuardRowsGo k d e
Proof
  Induct_on `k` >> rpt gen_tac >> Cases_on `e` >>
  asm_simp_tac (srw_ss()) [CL_projGuardRowsGoC_def, CL_projGuardRowsGo_def,
    CL_Cached_hasLooseBVarBC_spec, CL_Expr_instantiate1C_spec]
QED

(* Lean: ConLeche.Cached.Expr.hasLooseBVarInP_false  Verify_Cached_DiscC4.lean:951 *)
Theorem CL_Cached_Expr_hasLooseBVarInP_false:
  !(e:CL_Expr) (w:num) (d:num) (i:num).
    ~CL_Expr_hasLooseBVarInP w e d ==> d <= i ==> i < d + w ==> ~CL_Expr_hasLooseBVar i e
Proof
  Induct_on `e` >> rpt gen_tac >>
  simp_tac bool_ss [Once CL_Expr_hasLooseBVarInP_def, CL_Expr_case_def] >>
  TRY IF_CASES_TAC >> simp [] >> rpt strip_tac >>
  TRY (qpat_x_assum `CL_Expr_bvarB _ <= _` mp_tac >>
       simp [CL_Expr_bvarB_eq] >>
       metis_tac [LESS_EQ_TRANS, CL_Expr_hasLooseBVar_eq_false_of_bound]) >>
  fs [CL_Expr_hasLooseBVar_def] >>
  TRY (rename1 `i < d + w` >> `d + 1 <= i + 1` by decide_tac >>
       `i + 1 < d + 1 + w` by decide_tac) >>
  TRY decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Cached.Expr.hasLooseBVarInP_zero  Verify_Cached_DiscC4.lean:1008 *)
Theorem CL_Cached_Expr_hasLooseBVarInP_zero:
  !(e:CL_Expr) (d:num). ~CL_Expr_hasLooseBVarInP 0 e d
Proof
  Induct_on `e` >> gen_tac >>
  simp_tac bool_ss [Once CL_Expr_hasLooseBVarInP_def, CL_Expr_case_def] >>
  TRY IF_CASES_TAC >> asm_simp_tac (srw_ss()) [] >> decide_tac
QED

(* Lean: ConLeche.Cached.Expr.hasLooseBVarInC_spec  Verify_Cached_DiscC4.lean:1040 *)
Theorem CL_Cached_Expr_hasLooseBVarInC_spec:
  !(d:num) (w:num) (e:CL_Expr). CL_Expr_hasLooseBVarInC d w e <=> CL_Expr_hasLooseBVarInP w e d
Proof
  rpt gen_tac >> Cases_on `w = 0` >>
  simp [CL_Expr_hasLooseBVarInC_def, CL_Cached_Expr_hasLooseBVarInP_zero] >>
  Cases_on `CL_Expr_bvarB e <= d` >> simp [] >>
  ONCE_REWRITE_TAC [CL_Expr_hasLooseBVarInP_def] >> simp []
QED

(* Lean: ConLeche.Cached.Expr.hasLooseBVar_instantiateList_fvars_lt  Verify_Cached_DiscC4.lean:1050 *)
Theorem CL_Cached_Expr_hasLooseBVar_instantiateList_fvars_lt:
  !(acc:CL_Expr list).
    (!(a:CL_Expr). MEM a acc ==> (?(k:num) (t:CL_Expr). a = CL_Expr_fvar k t)) ==>
    (!(e:CL_Expr) (off:num) (i:num).
       i < off ==> (CL_Expr_hasLooseBVar i (CL_Expr_instantiateList e acc off) <=> CL_Expr_hasLooseBVar i e))
Proof
  Induct_on `acc` >> simp [CL_Expr_instantiateList_nil] >>
  rpt strip_tac >>
  `?k t. h = CL_Expr_fvar k t` by metis_tac [MEM] >>
  `!a. MEM a acc ==> ?k t. a = CL_Expr_fvar k t` by metis_tac [MEM] >>
  gvs [CL_Expr_instantiateList_cons, CL_Expr_hasLooseBVar_instantiate1_lt,
       CL_Expr_looseBVarsBounded_def] >>
  rename1 `i < off` >> `i < off + 1` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Cached.projGuardFastC_below  Verify_Cached_DiscC4.lean:1064 *)
Theorem CL_Cached_projGuardFastC_below:
  !(k:num) (j:num) (e:CL_Expr) (dom:CL_Expr).
    CL_projGuardFastC k j e = SOME dom ==> (!(i:num). i < j ==> ~CL_Expr_hasLooseBVar i e)
Proof
  Induct_on `k` >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_projGuardFastC_def] >> TRY IF_CASES_TAC >>
  fs [CL_Cached_Expr_hasLooseBVarInC_spec, CL_Expr_hasLooseBVar_def] >>
  rpt strip_tac >>
  TRY (rename1 `i < j` >> `i + 1 < j + 1` by decide_tac) >>
  metis_tac [GEN_ALL (SIMP_RULE (srw_ss()) []
    (Q.SPECL [`e`, `w`, `0`, `i`] CL_Cached_Expr_hasLooseBVarInP_false)),
    GEN_ALL (SIMP_CONV (srw_ss()) [CL_Expr_hasLooseBVar_def]
      ``CL_Expr_hasLooseBVar i (CL_Expr_forallE a b)``)]
QED

(* Lean: ConLeche.Cached.projGuardFastC_rows  Verify_Cached_DiscC4.lean:1094 *)
Theorem CL_Cached_projGuardFastC_rows:
  !(acc:CL_Expr list).
    (!(a:CL_Expr). MEM a acc ==> (?(k:num) (t:CL_Expr). a = CL_Expr_fvar k t)) ==>
    (!(k:num) (j:num) (d:num) (e:CL_Expr) (dom:CL_Expr).
       CL_projGuardFastC k j e = SOME dom ==>
       CL_projGuardRowsGo k d (CL_Expr_instantiateList e acc j) =
         SOME [(d + k, CL_Expr_instantiateList dom acc (j + k))])
Proof
  rpt gen_tac >> strip_tac >> Induct_on `k` >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_projGuardFastC_def] >> TRY IF_CASES_TAC >> fs [] >>
  simp [CL_Expr_instantiateList_def, CL_projGuardRowsGo_def] >>
  strip_tac >> rename1 `CL_projGuardFastC k (j + 1) body = SOME dom` >>
  `~CL_Expr_hasLooseBVar 0 body` by
    (drule_then (qspec_then `0` mp_tac) CL_Cached_projGuardFastC_below >> simp []) >>
  `~CL_Expr_hasLooseBVarB 0 (CL_Expr_instantiateList body acc (j + 1))` by
    (simp [CL_Expr_hasLooseBVarB_eq] >>
     qspecl_then [`acc`] mp_tac CL_Cached_Expr_hasLooseBVar_instantiateList_fvars_lt >>
     simp [] >> disch_then (qspecl_then [`body`, `j + 1`, `0`] mp_tac) >> simp []) >>
  `CL_projGuardRowsGo k (d + 1) (CL_Expr_instantiateList body acc (j + 1)) =
     SOME [((d + 1) + k, CL_Expr_instantiateList dom acc ((j + 1) + k))]` by
    (first_x_assum irule >> simp []) >>
  fs [GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Cached.projGuardRowsC_none  Verify_Cached_DiscC4.lean:1134 *)
Theorem CL_Cached_projGuardRowsC_none:
  !(nP:num) (idx:num) (cty:CL_Expr).
    CL_openPisAtFvars nP cty 0 = NONE ==> CL_projGuardRowsC nP idx cty = NONE
Proof
  rpt strip_tac >> simp [CL_projGuardRowsC_def] >>
  Cases_on `CL_openPisRawGoC [] nP cty 0` >> simp [] >> PairCases_on `x` >>
  mp_tac (Q.SPECL [`nP`, `cty`, `0`] CL_Cached_openPisAtFvarsC_eq) >>
  simp [CL_openPisAtFvarsC_def, CL_openPisAtFvarsGoC_def]
QED
