Theory CL3_Verify_Inductives_ClassMatchRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Env CLT3_Kernel_ExprOps CL_Kernel_Expr_2 CLT3_Kernel_CheckerBase
  CLT_Kernel_ExprOps CL_Verify_Subst_1 CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Name CLT_Kernel_Level CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Inductives_ClassMatchRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.targetParamsDefEq_self  Verify_Inductives_ClassMatchRun.lean:289 *)
Theorem CL_targetParamsDefEq_self:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (d:num) (absM:CL_Expr -> CL_Expr) (pfvs:CL_Expr list) (ass:CL_Expr list).
    (!(a:CL_Expr). MEM a ass ==> CL_Expr_bvarB a = 0 /\ CL_Expr_fvarB a <= LENGTH pfvs) ==>
    CL_targetParamsDefEq_CheckM ops env d absM pfvs ass ass = CL_Except_ok T
Proof
  rpt gen_tac >>
  Induct_on `ass` >> simp [CL_targetParamsDefEq_CheckM_def] >>
  metis_tac []
QED

(* Lean: ConLeche.ErasedEqs.symm  Verify_Inductives_ClassMatchRun.lean:300 *)
Theorem CL_ErasedEqs_symm:
  !(ass:CL_Expr list) (bs:CL_Expr list). CL_ErasedEqs ass bs ==> CL_ErasedEqs bs ass
Proof
  Induct_on `ass` >> Cases_on `bs` >> simp [CL_ErasedEqs_def] >>
  metis_tac [CL_Expr_ErasedEq_symm]
QED

(* Lean: ConLeche.targetClassMatch_self  Verify_Inductives_ClassMatchRun.lean:304 *)
Theorem CL_targetClassMatch_self:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (eds:CL_Expr list).
    (!(a:CL_Expr). MEM a ds ==> CL_Expr_bvarB a = 0 /\ CL_Expr_fvarB a <= LENGTH pfvs) ==>
    CL_ErasedEqs ds eds ==>
    CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds us eds = CL_Except_ok T
Proof
  rpt strip_tac >>
  sg `CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds us eds =
      CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds us ds`
  >- (irule CL_targetClassMatch_congr >> metis_tac [CL_ErasedEqs_symm]) >>
  pop_assum SUBST1_TAC >>
  simp [CL_targetClassMatch_CheckM_def, CL_isEquivList_self] >>
  irule CL_targetParamsDefEq_self >> first_assum ACCEPT_TAC
QED
