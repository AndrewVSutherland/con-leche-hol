Theory CL3_Verify_Cached_IndWalksC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CL_Kernel_ExprOps_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Cached_ExprOpsC_1 CL3_Cached_ExprOpsC_2 CL3_Verify_Cached_IndWalksC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.targetAbsC_spec  Verify_Cached_IndWalksC.lean:141 *)
Theorem CL_Expr_targetAbsC_spec:
  !(names:CL_Name list) (lvls:CL_Level list) (holes:CL_Expr list) (e:CL_Expr).
    CL_Expr_targetAbsC names lvls holes e = CL_targetAbs names lvls holes e
Proof
  simp [CL_Expr_targetAbsC_def, CL_Expr_targetAbsP_spec]
QED

(* Lean: ConLeche.Expr.instPisWithC_eq  Verify_Cached_IndWalksC.lean:148 *)
Theorem CL_Expr_instPisWithC_eq:
  !(ass:CL_Expr list) (e:CL_Expr). CL_Expr_instPisWithC ass e = CL_instPisWith ass e
Proof
  Induct_on `ass` >> Cases_on `e` >>
  simp [CL_Expr_instPisWithC_def, CL_instPisWith_def, CL_Expr_instantiate1C_spec]
QED

(* Lean: ConLeche.Expr.targetPiDomsWithC_eq  Verify_Cached_IndWalksC.lean:163 *)
Theorem CL_Expr_targetPiDomsWithC_eq:
  !(xs:CL_Expr list) (e:CL_Expr). CL_Expr_targetPiDomsWithC xs e = CL_targetPiDomsWith xs e
Proof
  Induct_on `xs` >> Cases_on `e` >>
  simp [CL_Expr_targetPiDomsWithC_def, CL_targetPiDomsWith_def,
        CL_Expr_instantiate1C_spec]
QED

(* Lean: ConLeche.Expr.depthP_spec  Verify_Cached_IndWalksC.lean:181 *)
Theorem CL_Expr_depthP_spec:
  !(e:CL_Expr). CL_Expr_depthP e = CL_Expr_depth e
Proof
  Induct >> simp [CL_Expr_depthP_def, CL_Expr_depth_def]
QED

(* Lean: ConLeche.Expr.depthC_spec  Verify_Cached_IndWalksC.lean:186 *)
Theorem CL_Expr_depthC_spec:
  !(e:CL_Expr). CL_Expr_depthC e = CL_Expr_depth e
Proof
  simp [CL_Expr_depthC_def, CL_Expr_depthP_spec]
QED

(* Lean: ConLeche.Cached.hasLooseBVarBC_spec  Verify_Cached_IndWalksC.lean:198 *)
Theorem CL_Cached_hasLooseBVarBC_spec:
  !(i:num) (e:CL_Expr). CL_Expr_hasLooseBVarBC i e <=> CL_Expr_hasLooseBVarB i e
Proof
  rpt gen_tac >> Cases_on `CL_Expr_bvarB e <= i` >>
  simp [CL_Expr_hasLooseBVarBC_def, CL_Expr_hasLooseBVarBP_def] >>
  metis_tac [CL_Expr_hasLooseBVarBP_cut, CL_Expr_hasLooseBVarBP_def]
QED

(* Lean: ConLeche.Cached.openPisAtFvarsGoC_eq  Verify_Cached_IndWalksC.lean:208 *)
Theorem CL_Cached_openPisAtFvarsGoC_eq:
  !(n:num) (e:CL_Expr) (i:num) (acc:CL_Expr list).
    (!(a:CL_Expr). MEM a acc ==> (?(k:num) (t:CL_Expr). a = CL_Expr_fvar k t)) ==>
    CL_openPisAtFvarsGoC acc n e i = CL_openPisAtFvars n (CL_Expr_instantiateList e acc 0) i
Proof
  Induct_on `n`
  >- simp [CL_openPisAtFvarsGoC_def, CL_openPisRawGoC_def,
           CL_openPisAtFvars_def, CL_Expr_instantiateListC_spec]
  >> gen_tac >> Cases_on `e`
  >> TRY (simp [CL_openPisAtFvarsGoC_def, CL_openPisRawGoC_def,
                CL_Expr_instantiateList_def, CL_openPisAtFvars_def] >> NO_TAC)
  >~ [`CL_Expr_bvar j`] >-
   (rpt strip_tac >> simp [CL_openPisAtFvarsGoC_def, CL_openPisRawGoC_def,
                           CL_Expr_instantiateList_def, CL_openPisAtFvars_def] >>
    IF_CASES_TAC >> simp [CL_openPisAtFvars_def] >>
    `?k t. EL j acc = CL_Expr_fvar k t` by metis_tac [EL_MEM] >>
    simp [CL_Expr_instantiateList_def, CL_openPisAtFvars_def])
  >> rename1 `CL_Expr_forallE dom body`
  >> rpt gen_tac >> disch_tac
  >> `!a. MEM a (CL_Expr_fvar i (CL_Expr_instantiateList dom acc 0)::acc) ==>
          ?k t. a = CL_Expr_fvar k t` by (simp [MEM] >> metis_tac [])
  >> qpat_x_assum `!e i acc. _`
       (qspecl_then [`body`, `i + 1`,
          `CL_Expr_fvar i (CL_Expr_instantiateList dom acc 0)::acc`] mp_tac)
  >> impl_tac >- FIRST_ASSUM ACCEPT_TAC
  >> simp [CL_Expr_instantiateList_cons]
  >> disch_then (fn th => simp [CL_Expr_instantiateList_def, CL_openPisAtFvars_def, GSYM th])
  >> simp [CL_openPisAtFvarsGoC_def, CL_openPisRawGoC_def, CL_Expr_instantiateListC_spec]
  >> Cases_on `CL_openPisRawGoC (CL_Expr_fvar i (CL_Expr_instantiateList dom acc 0)::acc)
                                n body (i + 1)` >> simp []
  >> rename1 `_ = SOME p` >> PairCases_on `p` >> simp []
QED

(* Lean: ConLeche.Cached.openPisRawGoC_fvars  Verify_Cached_IndWalksC.lean:250 *)
Theorem CL_Cached_openPisRawGoC_fvars:
  !(acc:CL_Expr list) (n:num) (e:CL_Expr) (i:num) (fvs:CL_Expr list) (acc':CL_Expr list) (r:CL_Expr).
    (!(a:CL_Expr). MEM a acc ==> (?(k:num) (t:CL_Expr). a = CL_Expr_fvar k t)) ==>
    CL_openPisRawGoC acc n e i = SOME (fvs, (acc', r)) ==>
    (!(a:CL_Expr). MEM a acc' ==> (?(k:num) (t:CL_Expr). a = CL_Expr_fvar k t))
Proof
  Induct_on `n`
  >- simp [CL_openPisRawGoC_def]
  >> gen_tac >> gen_tac >> Cases_on `e` >> simp [CL_openPisRawGoC_def]
  >> rpt gen_tac >> disch_tac
  >> rename1 `CL_openPisRawGoC (CL_Expr_fvar i (CL_Expr_instantiateListC dom acc 0)::acc)
                               n body (i + 1)`
  >> `!a. MEM a (CL_Expr_fvar i (CL_Expr_instantiateListC dom acc 0)::acc) ==>
          ?k t. a = CL_Expr_fvar k t` by (simp [MEM] >> metis_tac [])
  >> Cases_on `CL_openPisRawGoC (CL_Expr_fvar i (CL_Expr_instantiateListC dom acc 0)::acc)
                                n body (i + 1)` >> fs []
  >> rename1 `_ = SOME p` >> PairCases_on `p` >> fs []
  >> strip_tac >> gvs []
  >> rename1 `CL_openPisRawGoC _ n _ _ = SOME (fvs0, acc0, r0)`
  >> qpat_x_assum `!acc e i fvs acc' r. _`
       (qspecl_then [`CL_Expr_fvar i (CL_Expr_instantiateListC dom acc 0)::acc`,
                     `body`, `i + 1`, `fvs0`, `acc0`, `r0`] mp_tac)
  >> simp [MEM] >> disch_then match_mp_tac >> FIRST_ASSUM ACCEPT_TAC
QED

(* Lean: ConLeche.Cached.openPisAtFvarsC_eq  Verify_Cached_IndWalksC.lean:280 *)
Theorem CL_Cached_openPisAtFvarsC_eq:
  !(n:num) (e:CL_Expr) (i:num). CL_openPisAtFvarsC n e i = CL_openPisAtFvars n e i
Proof
  simp [CL_openPisAtFvarsC_def, CL_Cached_openPisAtFvarsGoC_eq,
        CL_Expr_instantiateList_nil]
QED
