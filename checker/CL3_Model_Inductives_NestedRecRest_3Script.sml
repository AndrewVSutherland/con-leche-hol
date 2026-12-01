Theory CL3_Model_Inductives_NestedRecRest_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Term_Syntax
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Reading_LpDefF_1
  CL3_Model_Reading_LpDefF_2 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_NestedRecRest_1
  CL3_Model_Inductives_NestedRecRest_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lpDefF_openPisAtFvars  Model_Inductives_NestedRecRest.lean:180 *)
Theorem CL_Model_lpDefF_openPisAtFvars:
  !(ps:CL_Name list) (n:num) (e:CL_Expr) (i:num) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e i = SOME (fvs, body) ==>
    CL_Model_lpDefF ps e ==>
    (!(x:CL_Expr). MEM x fvs ==> CL_Model_lpDefF ps (CL_Expr_fvarTypeD x)) /\ CL_Model_lpDefF ps body
Proof
  gen_tac >> Induct_on `n`
  >- simp [CL_openPisAtFvars_def]
  >> Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs(), CL_Model_lpDefF_def]
  >> rpt gen_tac >> strip_tac >> strip_tac
  >> qpat_x_assum `!e i fvs body. CL_openPisAtFvars _ e i = SOME (fvs,body) ==> _`
       (fn ih => gvs [] >> drule_then mp_tac ih)
  >> impl_tac
  >- (irule CL_Model_lpDefF_instantiate1 >> simp [CL_Model_lpDefF_def] >> first_assum ACCEPT_TAC)
  >> strip_tac
  >> simp [MEM] >> rpt strip_tac >> gvs [CL_Expr_fvarTypeD_def]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.readOpenedDoms_params  Model_Inductives_NestedRecRest.lean:208 *)
Theorem CL_Model_readOpenedDoms_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ps:CL_Name list) (psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(q:CL_Name). MEM q ps ==> psi1 q = psi2 q) ==>
          (!(d:num) (fvs:CL_Expr list).
             (!(x:CL_Expr). MEM x fvs ==> CL_Model_lpDefF ps (CL_Expr_fvarTypeD x)) ==>
             CL_Model_readOpenedDoms m env psi1 d fvs = CL_Model_readOpenedDoms m env psi2 d fvs)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac
  >> rpt gen_tac >> qid_spec_tac `d` >> Induct_on `fvs`
  >- simp [CL_Model_readOpenedDoms_def]
  >> rpt gen_tac >> strip_tac
  >> `CL_Verify_denote m env psi1 d (CL_Expr_fvarTypeD h) =
      CL_Verify_denote m env psi2 d (CL_Expr_fvarTypeD h)` by
       metis_tac [MEM, CL_Model_denote_params_extF]
  >> `CL_Model_readOpenedDoms m env psi1 (d + 1) fvs =
      CL_Model_readOpenedDoms m env psi2 (d + 1) fvs` by
       (first_x_assum irule >> fs [MEM] >> metis_tac [])
  >> simp [CL_Model_readOpenedDoms_def]
QED
