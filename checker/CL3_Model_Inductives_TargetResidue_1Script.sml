Theory CL3_Model_Inductives_TargetResidue_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT_Kernel_Name
  CLT_Kernel_ExprOps CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Reading_LpDefF_1 CL3_Model_Reading_LpDefF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtB_at  Model_Inductives_TargetResidue.lean:52 *)
Theorem CL_Model_tgtB_at:
  !(p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
    oEL j (CL_tgtRs out) = SOME r ==>
    (!(i:num) (ctor:CL_ConstantVal # num).
       oEL i (SND (SND (SND r))) = SOME ctor ==>
       CL_Model_tgtB p out j i = CL_BlockShape_rulePrefixAt p j + SND ctor)
Proof
  rpt strip_tac >>
  drule_all CL_Model_tgtCtorOf_at >>
  simp [CL_Model_tgtB_def, CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def]
QED

(* Lean: ConLeche.Model.lpDefF_mkAppN_args  Model_Inductives_TargetResidue.lean:67 *)
Theorem CL_Model_lpDefF_mkAppN_args:
  !(ps:CL_Name list) (ass:CL_Expr list) (f:CL_Expr).
    CL_Model_lpDefF ps (CL_Expr_mkAppN f ass) ==>
    CL_Model_lpDefF ps f /\ (!(a:CL_Expr). MEM a ass ==> CL_Model_lpDefF ps a)
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `CL_Expr_app f h` mp_tac) >>
  simp [CL_Model_lpDefF_def] >> metis_tac []
QED
