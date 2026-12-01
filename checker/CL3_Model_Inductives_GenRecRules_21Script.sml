Theory CL3_Model_Inductives_GenRecRules_21
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_ErasedEq_1 CLT_Kernel_Env CL_Kernel_ExprOps_1
  CL_Verify_Subst_1 CLT_Verify_Denote CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_19
  CL3_Model_Inductives_GenRecRules_20
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readLamBs_eq_readOpened  Model_Inductives_GenRecRules.lean:1273 *)
Theorem CL_Model_readLamBs_eq_readOpened:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (j:num) (bl:CL_Expr list) (xs:CL_Expr list).
    LENGTH bl = LENGTH xs ==>
    (!(k:num) (b:CL_Expr) (y:CL_Expr).
       oEL k bl = SOME b ==> oEL k xs = SOME y ==> CL_Expr_ErasedEq b (CL_Expr_fvarTypeD y)) ==>
    CL_Model_readLamBs acval env psi j bl = CL_Model_readOpenedDoms acval env psi j xs
Proof
  ntac 3 gen_tac >> Induct_on `bl` >> rpt gen_tac >> Cases_on `xs` >>
  simp[CL_Model_readLamBs_def, CL_Model_readOpenedDoms_def] >>
  rpt strip_tac
  >- (first_x_assum (qspecl_then [`0`,`h`,`h'`] mp_tac) >> simp[oEL_THM] >>
      strip_tac >> drule CL_Verify_denote_erasedEq >> simp[])
  >> first_x_assum irule >> simp[] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SUC k`,`b`,`y`] mp_tac) >> fs[oEL_THM]
QED
