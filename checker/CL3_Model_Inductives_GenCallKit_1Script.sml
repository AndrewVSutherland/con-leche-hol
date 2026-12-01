Theory CL3_Model_Inductives_GenCallKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CL_Verify_Subst_1 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2 CL3_Model_Inductives_TargetRecRead_3
  CL3_Model_Inductives_TargetNodeRead_1
Libs intLib wordsLib


val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem instantiateList_list_rel[local]:
  !vs vs'. LIST_REL CL_Expr_ErasedEq vs vs' ==>
    !e d. CL_Expr_ErasedEq (CL_Expr_instantiateList e vs d)
                         (CL_Expr_instantiateList e vs' d)
Proof
  Induct_on `vs` >> Cases_on `vs'` >>
  simp [CL_Expr_instantiateList_nil, CL_Expr_ErasedEq_rfl] >>
  rpt strip_tac >> simp [CL_Expr_instantiateList_cons] >>
  irule CL_Expr_ErasedEq_instantiate1 >> metis_tac []
QED

(* Lean: ConLeche.Model.gc_instantiateList_congr  Model_Inductives_GenCallKit.lean:36 *)
Theorem CL_Model_gc_instantiateList_congr:
  !(vs:CL_Expr list) (vs':CL_Expr list).
    LENGTH vs = LENGTH vs' ==>
    (!(j:num). j < LENGTH vs ==> j < LENGTH vs' ==> CL_Expr_ErasedEq (EL j vs) (EL j vs')) ==>
    (!(e:CL_Expr) (d:num).
       CL_Expr_ErasedEq (CL_Expr_instantiateList e vs d) (CL_Expr_instantiateList e vs' d))
Proof
  rpt strip_tac >> irule instantiateList_list_rel >>
  simp [LIST_REL_EL_EQN] >> metis_tac []
QED

(* Lean: ConLeche.Model.gc_locList_erased  Model_Inductives_GenCallKit.lean:50 *)
Theorem CL_Model_gc_locList_erased:
  !(D:num) (os:CL_Expr list).
    CL_Model_LocList D (LENGTH os) os ==>
    (!(e:CL_Expr) (d:num).
       CL_Expr_ErasedEq (CL_Expr_instantiateList e os d)
         (CL_Expr_instantiateList e (CL_Model_locOpen D (LENGTH os)) d))
Proof
  rpt gen_tac >> disch_tac >>
  irule CL_Model_gc_instantiateList_congr >>
  simp [CL_Model_locOpen_def, LENGTH_COUNT_LIST] >> rpt strip_tac >>
  fs [CL_Model_LocList_def] >>
  first_x_assum (qspec_then `j` mp_tac) >>
  simp [oEL_EQ_EL] >> strip_tac >>
  qpat_x_assum `CL_Expr_fvar _ _ = EL _ _` (assume_tac o GSYM) >>
  simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, CL_Expr_ErasedEq_def]
QED
