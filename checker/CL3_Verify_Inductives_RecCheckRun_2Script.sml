Theory CL3_Verify_Inductives_RecCheckRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_ExprOps CLT_Kernel_Env CL_Kernel_Expr_2 CLT3_Kernel_CheckerBase CL_Kernel_Name_1
  CL_Kernel_ExprOps_1 CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_RecCheckRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.targetK53_true  Verify_Inductives_RecCheckRun.lean:171 *)
Theorem CL_targetK53_true:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (majDom:CL_Expr) (f:CL_Expr).
    CL_targetK53_CheckM ops env p formerTys Mc tele majDom f = CL_Except_ok T ==>
    (?(teleW:CL_Expr list) (leafW:CL_Expr) (II:CL_Name) (us':CL_Level list) (us:CL_Level list).
       CL_Expr_stripPis (LENGTH tele) f = SOME (teleW, leafW) /\
       MAP CL_Expr_eraseFVarTys teleW = MAP CL_Expr_eraseFVarTys tele /\
       CL_Expr_getAppFn leafW = CL_Expr_const II us' /\
       CL_Expr_getAppFn majDom = CL_Expr_const II us /\
       LENGTH (CL_Expr_getAppArgs leafW) = LENGTH (CL_Expr_getAppArgs majDom) /\
       MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs leafW)) =
         MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs majDom)) /\
       CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0
         (CL_Expr_mkAppN (CL_Expr_const II us') (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))) /\
       CL_targetClassMatch_CheckM ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
         (TAKE Mc.nPc (CL_Expr_getAppArgs leafW)) =
         CL_Except_ok T)
Proof
  rpt gen_tac >> simp [CL_targetK53_CheckM_def] >>
  Cases_on `CL_Expr_stripPis (LENGTH tele) f` >> simp [] >>
  PairCases_on `x` >> simp [] >>
  IF_CASES_TAC >> simp [] >>
  Cases_on `CL_Expr_getAppFn x1` >> simp [] >>
  Cases_on `CL_Expr_getAppFn majDom` >> simp [] >>
  IF_CASES_TAC >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.instPisWith_eq_instPisAt  Verify_Inductives_RecCheckRun.lean:216 *)
Theorem CL_instPisWith_eq_instPisAt:
  !(ass:CL_Expr list) (e:CL_Expr).
    CL_instPisWith ass e = OPTION_MAP (\(x:CL_Expr list # CL_Expr). SND x) (CL_Expr_instPisAt ass e)
Proof
  Induct_on `ass` >> simp [CL_instPisWith_def, CL_Expr_instPisAt_def] >>
  gen_tac >> Cases_on `e` >> simp [CL_instPisWith_def, CL_Expr_instPisAt_def] >>
  rename1 `CL_Expr_instantiate1 body a 0` >>
  Cases_on `CL_Expr_instPisAt ass (CL_Expr_instantiate1 body a 0)` >> simp [] >>
  PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.openPisAtFvars_prefix  Verify_Inductives_RecCheckRun.lean:228 *)
Theorem CL_openPisAtFvars_prefix:
  !(k:num) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr).
    k <= n ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    (?(o':CL_Expr). CL_openPisAtFvars k e d = SOME (TAKE k fvs, o'))
Proof
  Induct_on `k` >> simp [CL_openPisAtFvars_def] >>
  Cases_on `n` >> simp [] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_openPisAtFvars_def] >>
  rpt strip_tac >> gvs [AllCaseEqs()] >>
  first_x_assum drule >> disch_then drule >>
  strip_tac >> simp []
QED
