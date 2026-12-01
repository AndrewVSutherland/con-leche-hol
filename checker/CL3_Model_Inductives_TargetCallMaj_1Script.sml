Theory CL3_Model_Inductives_TargetCallMaj_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Shift CLT3_Kernel_Inductives_Positivity CL_Verify_Subst_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_TargetNodeRb_1 CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2
  CL3_Model_Inductives_TargetCallTie_1 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4
  CL3_Kernel_Inductives_RecCheck_1 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substFvars_congr_below  Model_Inductives_TargetCallMaj.lean:38 *)
Theorem CL_Model_substFvars_congr_below:
  !(D:num) (s:num -> CL_Expr) (b0:num) (b:num).
    b0 <= b ==>
    (!(X:CL_Expr). CL_Expr_fvarsBelow b0 X ==> CL_Expr_substFvars b D s X = CL_Expr_substFvars b0 D s X)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_substFvars_def] >>
  rw [] >> gvs [] >> metis_tac [LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.Model.readback_erasedEq_substFvars  Model_Inductives_TargetCallMaj.lean:58 *)
Theorem CL_Model_readback_erasedEq_substFvars:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (fvsF:CL_Expr list) (b:num) (D:num).
    CL_NestCtx_hiAt ctx (LENGTH prog) <= b ==>
    (!(x:CL_Expr).
       CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog)) x ==>
       CL_Expr_ErasedEq (CL_Model_nodeRb ctx prog x)
         (CL_Expr_substFvars b D (CL_Model_callSubst ctx prog fvsF) x))
Proof
  rpt strip_tac >>
  ‘CL_Expr_substFvars b D (CL_Model_callSubst ctx prog fvsF) x =
   CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog)) D (CL_Model_callSubst ctx prog fvsF) x’
    by metis_tac [CL_Model_substFvars_congr_below] >>
  pop_assum SUBST1_TAC >> simp [CL_Model_nodeRb_def] >>
  irule CL_Expr_replaceFVars_erasedEq_substFvars >> asm_rewrite_tac [] >>
  rpt strip_tac >> Cases_on ‘v < ctx.nP’
  >- simp [CL_Model_nestHoleImg_none_of_lt, CL_Model_callSubst_def,
           CL_Option_getD_def, GSYM CL_Expr_eraseFVarTys_eq_iff,
           CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def] >>
  ‘?e. CL_nestHoleImg ctx prog v = SOME e’ by
    metis_tac [CL_nestHoleImg_isSome, NOT_LESS] >>
  simp [CL_Model_callSubst_def, CL_Option_getD_def, GSYM CL_Expr_eraseFVarTys_eq_iff]
QED
