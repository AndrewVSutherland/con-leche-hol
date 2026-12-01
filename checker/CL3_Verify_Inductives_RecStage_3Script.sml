Theory CL3_Verify_Inductives_RecStage_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Level CLT3_Kernel_Inductives_BlockRec CLT_Kernel_Expr
  CLT3_Kernel_Env CLT3_Kernel_Inductives_SumInstall CL3_Kernel_Inductives_BlockShape_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.targetRecPins_inv  Verify_Inductives_RecStage.lean:363 *)
Theorem CL_targetRecPins_inv:
  !(block:CL_ConstantInfo list) (q:CL_BlockShape).
    CL_targetRecPins_CheckM q block = CL_Except_ok () ==> CL_RecPinsF q
Proof
  rw [CL_targetRecPins_CheckM_def, CL_RecPinsF_def, CL_recAuxGot_def,
      CL_recAuxWant_def, CL_Except_bind_def] >>
  rpt (IF_CASES_TAC >> fs [])
QED

(* Lean: ConLeche.recShape_at  Verify_Inductives_RecStage.lean:383 *)
Theorem CL_recShape_at:
  !(q:CL_BlockShape) (i:num) (rc:CL_RecShape).
    oEL i q.recs = SOME rc ==>
    CL_BlockShape_recTgtAt q i = rc.tgt /\
    CL_BlockShape_majorIdxAt q i = rc.mI /\
    CL_BlockShape_rulePrefixAt q i = rc.rP
Proof
  simp [CL_BlockShape_recTgtAt_def, CL_BlockShape_majorIdxAt_def,
        CL_BlockShape_rulePrefixAt_def, CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.blockLargeElimAllowed_plain  Verify_Inductives_RecStage.lean:390 *)
Theorem CL_blockLargeElimAllowed_plain:
  !(q:CL_BlockShape) (nested:bool). CL_blockLargeElimAllowed q nested ==> CL_blockLargeElimAllowed q F
Proof
  Cases_on `nested` >> simp [CL_blockLargeElimAllowed_def]
QED

(* Lean: ConLeche.tgtRulesR  Verify_Inductives_RecStage.lean:407 *)
Definition CL_tgtRulesR_def:
  (CL_tgtRulesR : CL_BlockShape -> (num -> CL_TargetMajor) -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (q:CL_BlockShape)
    (Ms:num -> CL_TargetMajor)
    (m:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) =
    (CL_recKExpected q (Ms m), CL_generatedRules (CL_BlockShape_rulePrefixAt q m) (Ms m) (FST (SND r)))
End

(* Lean: ConLeche.tgtMajorsOf  Verify_Inductives_RecStage.lean:414 *)
Definition CL_tgtMajorsOf_def:
  (CL_tgtMajorsOf : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> CL_TargetMajor)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (m:num) =
    FST (SND (CL_List_getD out m (CL_instInhabitedConstantVal, (CL_instInhabitedTargetMajor, []))))
End

(* Lean: ConLeche.consBlockRecsT_eq_R_gen  Verify_Inductives_RecStage.lean:419 *)
Theorem CL_consBlockRecsT_eq_R_gen:
  !(q:CL_BlockShape) (Ms:num -> CL_TargetMajor) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    (!(i:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i out = SOME t ==> Ms (m + i) = FST (SND t)) ==>
    CL_consBlockRecsT q m out env = CL_consBlockRecsR (CL_tgtRulesR q Ms) q m (CL_tgtRs out) env
Proof
  rpt gen_tac >> MAP_EVERY Q.ID_SPEC_TAC [`env`, `m`, `out`] >>
  Induct_on `out` >- simp [CL_tgtRs_def, CL_consBlockRecsT_def, CL_consBlockRecsR_def] >>
  rpt gen_tac >> disch_tac >>
  rename1 `CL_consBlockRecsT q m (h :: ts) env = _` >>
  PairCases_on `h` >>
  `Ms m = h1` by
    (first_x_assum (qspecl_then [`0`, `(h0,h1,h2)`] mp_tac) >> simp [oEL_def]) >>
  simp [CL_tgtRs_def, CL_consBlockRecsT_def, CL_consBlockRecsR_def, CL_tgtRulesR_def] >>
  simp [GSYM CL_tgtRs_def] >>
  first_x_assum irule >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`SUC i`, `t`] mp_tac) >>
  simp [oEL_def, numLib.DECIDE ``!m i. m + SUC i = m + 1 + i``]
QED

(* Lean: ConLeche.consBlockRecsT_eq_R  Verify_Inductives_RecStage.lean:435 *)
Theorem CL_consBlockRecsT_eq_R:
  !(q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    CL_consBlockRecsT q 0 out env =
      CL_consBlockRecsR (CL_tgtRulesR q (CL_tgtMajorsOf out)) q 0 (CL_tgtRs out) env
Proof
  rpt gen_tac >> irule CL_consBlockRecsT_eq_R_gen >>
  simp [CL_tgtMajorsOf_def, CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.tgtFireOf  Verify_Inductives_RecStage.lean:442 *)
Definition CL_tgtFireOf_def:
  (CL_tgtFireOf : CL_BlockShape -> (num -> CL_TargetMajor) -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire)
    (q:CL_BlockShape)
    (Ms:num -> CL_TargetMajor)
    (j:num)
    (xr:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) =
    case (Ms j).member of
      NONE => CL_auxRuleFire (Ms j) (CL_BlockShape_rulePrefixAt q j)
    | SOME _ => CL_RecRuleFire_plain
End

(* Lean: ConLeche.tgtFireOf_nested_eq  Verify_Inductives_RecStage.lean:451 *)
Theorem CL_tgtFireOf_nested_eq:
  !(q:CL_BlockShape) (Ms:num -> CL_TargetMajor) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) (lvls:CL_Level list) (pins:CL_Expr list).
    CL_tgtFireOf q Ms j r = CL_RecRuleFire_nested lvls pins ==>
    (Ms j).member = NONE /\
    lvls = (Ms j).lvls /\
    pins = MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt q j) 0) (Ms j).ds
Proof
  rpt gen_tac >> Cases_on `(Ms j).member` >>
  simp [CL_tgtFireOf_def, CL_auxRuleFire_def] >> metis_tac []
QED

(* Lean: ConLeche.tgtFireOf_of_out  Verify_Inductives_RecStage.lean:466 *)
Theorem CL_tgtFireOf_of_out:
  !(q:CL_BlockShape) (Ms:num -> CL_TargetMajor) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
    (Ms j).member = NONE ==>
    CL_tgtFireOf q Ms j r =
      CL_RecRuleFire_nested (Ms j).lvls
        (MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt q j) 0) (Ms j).ds)
Proof
  simp [CL_tgtFireOf_def, CL_auxRuleFire_def]
QED

Theorem recStage_oEL_MAP[local]:
  !xs i f. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM] >> simp [EL_MAP]
QED

(* Lean: ConLeche.recRulesShape_tgt  Verify_Inductives_RecStage.lean:475 *)
Theorem CL_recRulesShape_tgt:
  !(q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_RecRulesShape (CL_tgtRulesR q (CL_tgtMajorsOf out)) (CL_tgtRs out)
      (CL_tgtFireOf q (CL_tgtMajorsOf out))
Proof
  REWRITE_TAC [CL_RecRulesShape_def] >> rpt strip_tac >>
  `?t. oEL j out = SOME t /\
       r = (FST t, SND (SND t), (FST (SND t)).nIdx, (FST (SND t)).ctors)` by
    (qpat_x_assum `oEL j (CL_tgtRs out) = SOME r` mp_tac >>
     Cases_on `oEL j out` >>
     simp [CL_tgtRs_def, recStage_oEL_MAP] >> metis_tac []) >>
  gvs [] >>
  `CL_tgtMajorsOf out j = FST (SND t)` by
    fs [CL_tgtMajorsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  Cases_on `(FST (SND t)).member` >>
  fs [CL_tgtRulesR_def, CL_tgtFireOf_def, CL_generatedRules_def, MEM_MAP] >>
  TRY (qpat_x_assum `?x. _ /\ MEM x (CL_sumRules _ _)` strip_assume_tac) >>
  drule_then strip_assume_tac CL_sumRules_getElemQ >>
  gvs [] >> metis_tac []
QED
