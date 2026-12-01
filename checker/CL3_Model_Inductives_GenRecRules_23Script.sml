Theory CL3_Model_Inductives_GenRecRules_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Term_Syntax CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote CL_Kernel_ExprOps_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_19
  CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.closeTelescope_append'  Model_Inductives_GenRecRules.lean:1367 *)
Theorem CL_Model_closeTelescope_append':
  !(A:CL_Expr list) (B:CL_Expr list) (i:num) (body:CL_Expr).
    CL_closeTelescope (A ++ B) i body = CL_closeTelescope A i (CL_closeTelescope B (i + LENGTH A) body)
Proof
  Induct >> simp[CL_closeTelescope_def, ADD1]
QED

(* Lean: ConLeche.Model.readLamBs_getElem  Model_Inductives_GenRecRules.lean:1378 *)
Theorem CL_Model_readLamBs_getElem:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (j:num) (bs:CL_Expr list) (k:num).
    k < LENGTH bs ==>
    EL k (CL_Model_readLamBs acval env psi j bs) =
      CL_Option_getD (CL_Verify_denote acval env psi (j + k) (EL k bs)) CL_Term_instInhabitedTerm
Proof
  ntac 4 gen_tac >> qid_spec_tac `k` >> qid_spec_tac `j` >> Induct_on `bs` >> simp[] >>
  rpt gen_tac >> Cases_on `k` >> simp[CL_Model_readLamBs_def] >> simp[ADD1]
QED

(* Lean: ConLeche.Model.readOpenedDoms_getElem  Model_Inductives_GenRecRules.lean:1391 *)
Theorem CL_Model_readOpenedDoms_getElem:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (j:num) (xs:CL_Expr list) (k:num).
    k < LENGTH xs ==>
    EL k (CL_Model_readOpenedDoms acval env psi j xs) =
      CL_Option_getD (CL_Verify_denote acval env psi (j + k) (CL_Expr_fvarTypeD (EL k xs)))
        CL_Term_instInhabitedTerm
Proof
  ntac 4 gen_tac >> qid_spec_tac `k` >> qid_spec_tac `j` >> Induct_on `xs` >> simp[] >>
  rpt gen_tac >> Cases_on `k` >> simp[CL_Model_readOpenedDoms_def] >> simp[ADD1]
QED
