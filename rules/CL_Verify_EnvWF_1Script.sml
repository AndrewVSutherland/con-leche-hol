Theory CL_Verify_EnvWF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Env.findProj?_some  Verify_EnvWF.lean:19 *)
Theorem CL_Env_findProjQ_some:
  !env TT i entry.
    CL_Env_findProjQ env TT i = SOME entry ==>
    ?(tbl:CL_ProjTable). CL_Env_findTableQ env TT = SOME tbl /\
      i < tbl.numFields /\ entry = CL_ProjTable_entry tbl i
Proof
  rpt gen_tac >>
  Cases_on `CL_Env_findTableQ env TT` >>
  simp [CL_Env_findProjQ_def] >> rw []
QED

(* Lean: ConLeche.Env.findProj?_of_table  Verify_EnvWF.lean:34 *)
Theorem CL_Env_findProjQ_of_table:
  !env TT (tbl:CL_ProjTable).
    CL_Env_findTableQ env TT = SOME tbl ==>
    !i. i < tbl.numFields ==>
      CL_Env_findProjQ env TT i = SOME (CL_ProjTable_entry tbl i)
Proof
  simp [CL_Env_findProjQ_def] >> rw []
QED

Theorem find_some_mem_pred[local]:
  !xs P x. FIND P xs = SOME x ==> MEM x xs /\ P x
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.Env.findTable?_mem  Verify_EnvWF.lean:42 *)
Theorem CL_Env_findTableQ_mem:
  !(env:CL_Env) TT (tbl:CL_ProjTable).
    CL_Env_findTableQ env TT = SOME tbl ==>
    MEM tbl env.tables /\ tbl.structName = TT /\ IS_SOME (CL_Env_findQ env TT)
Proof
  rw [CL_Env_findTableQ_def] >>
  drule find_some_mem_pred >> simp []
QED

(* Lean: ConLeche.EnvWF.table  Verify_EnvWF.lean:221 *)
Theorem CL_EnvWF_table:
  !env. CL_EnvWF env ==>
    !TT tbl. CL_Env_findTableQ env TT = SOME tbl ==> CL_TableWF env tbl
Proof
  rw [CL_EnvWF_def] >>
  drule CL_Env_findTableQ_mem >> metis_tac []
QED

(* Lean: ConLeche.NatKinds  Verify_EnvWF.lean:228 *)
Definition CL_NatKinds_def:
  CL_NatKinds env <=>
    (!c. CL_Env_findQ env CL_natName = SOME c ==>
      ?cv caps. c = CL_ConstantInfo_indInfo cv caps) /\
    (!c. CL_Env_findQ env CL_natZeroName = SOME c ==>
      ?cv nP nF TT. c = CL_ConstantInfo_ctorInfo cv nP nF TT) /\
    (!c. CL_Env_findQ env CL_natSuccName = SOME c ==>
      ?cv nP nF TT. c = CL_ConstantInfo_ctorInfo cv nP nF TT)
End

(* Lean: ConLeche.Env.find?_name  Verify_EnvWF.lean:596 *)
Theorem CL_Env_findQ_name:
  !env n ci. CL_Env_findQ env n = SOME ci ==> CL_ConstantInfo_name ci = n
Proof
  rw [CL_Env_findQ_def] >>
  drule find_some_mem_pred >> simp []
QED

(* Lean: ConLeche.Env.find?_mem  Verify_EnvWF.lean:603 *)
Theorem CL_Env_findQ_mem:
  !(env:CL_Env) n ci. CL_Env_findQ env n = SOME ci ==> MEM ci env.consts
Proof
  rw [CL_Env_findQ_def] >>
  drule find_some_mem_pred >> simp []
QED

(* Lean: ConLeche.EnvWF.ctorHead  Verify_EnvWF.lean:609 *)
Theorem CL_EnvWF_ctorHead:
  !env. CL_EnvWF env ==>
    !c (cv:CL_ConstantVal) nP nF TT.
      CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT) ==>
      ?us. CL_Expr_getAppFn (CL_Expr_piResult cv.type) = CL_Expr_const TT us
Proof
  rw [CL_EnvWF_def] >>
  drule_then assume_tac CL_Env_findQ_mem >>
  `CL_CtorWF (CL_ConstantInfo_ctorInfo cv nP nF TT)` by metis_tac [] >>
  fs [CL_CtorWF_def]
QED
