Theory CL_Verify_EnvPreds_1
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1 CL_Verify_EnvWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.TowerHead  Verify_EnvPreds.lean:45 *)
Definition CL_TowerHead_def:
  CL_TowerHead env (entry:CL_ProjEntry) <=>
    ~MEM entry.structName CL_reservedBasisNames /\
    ~MEM (CL_Name_str entry.structName (CL_Str "rec")) CL_reservedBasisNames /\
    ~MEM entry.ctor CL_reservedBasisNames /\
    entry.idx < entry.numFields /\
    (?(cvT:CL_ConstantVal) caps.
       CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       cvT.levelParams = entry.levelParams) /\
    (?(cvC:CL_ConstantVal) TT.
       CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC entry.numParams entry.numFields TT) /\
       cvC.levelParams = entry.levelParams /\
       IS_SOME (CL_Expr_stripPis (entry.numParams + entry.numFields) cvC.type))
End

(* Lean: ConLeche.TableHead.entry  Verify_EnvPreds.lean:83 *)
Theorem CL_TableHead_entry:
  !env (tbl:CL_ProjTable). CL_TableHead env tbl ==>
    !i. i < tbl.numFields ==> CL_TowerHead env (CL_ProjTable_entry tbl i)
Proof
  simp [CL_TableHead_def, CL_TowerHead_def, CL_ProjTable_entry_def]
QED

(* Lean: ConLeche.ProjOkT.towerHead  Verify_EnvPreds.lean:113 *)
Theorem CL_ProjOkT_towerHead:
  !env. CL_ProjOkT env ==>
    !sn i entry. CL_Env_findProjQ env sn i = SOME entry ==> CL_TowerHead env entry
Proof
  rpt strip_tac >>
  gvs [CL_ProjOkT_def, CL_Env_findProjQ_def, AllCaseEqs ()] >>
  metis_tac [CL_TableHead_entry]
QED
