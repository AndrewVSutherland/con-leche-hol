Theory CL_Kernel_Expr_2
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.bvarBRaw_sort  Kernel_Expr.lean:581 *)
Theorem CL_Expr_bvarBRaw_sort:
  !u. CL_Expr_bvarBRaw (CL_Expr_sort u) = 0
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack]
QED

(* Lean: ConLeche.Expr.bvarBRaw_const  Kernel_Expr.lean:585 *)
Theorem CL_Expr_bvarBRaw_const:
  !n us. CL_Expr_bvarBRaw (CL_Expr_const n us) = 0
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack]
QED

(* Lean: ConLeche.Expr.bvarBRaw_lit  Kernel_Expr.lean:590 *)
Theorem CL_Expr_bvarBRaw_lit:
  !l. CL_Expr_bvarBRaw (CL_Expr_lit l) = 0
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack]
QED

(* Lean: ConLeche.Expr.bvarBRaw_app  Kernel_Expr.lean:594 *)
Theorem CL_Expr_bvarBRaw_app:
  !f a. CL_Expr_bvarBRaw (CL_Expr_app f a) = MAX (CL_Expr_bvarBRaw f) (CL_Expr_bvarBRaw a)
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
        CL_bvarOfData_lt, CL_fvarOfData_lt, CL_max_lt_32768] >>
  simp [CL_toNat_max]
QED

(* Lean: ConLeche.Expr.bvarBRaw_lam  Kernel_Expr.lean:602 *)
Theorem CL_Expr_bvarBRaw_lam:
  !ty b. CL_Expr_bvarBRaw (CL_Expr_lam ty b) =
    MAX (CL_Expr_bvarBRaw ty) (if CL_Expr_bvarBRaw b = CL_satRange then CL_satRange else CL_Expr_bvarBRaw b - 1)
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
        CL_bvarOfData_lt, CL_fvarOfData_lt, CL_max_lt_32768, CL_satPred_lt] >>
  simp [CL_toNat_max, CL_Expr_toNat_satPred, CL_bvarOfData_lt]
QED

(* Lean: ConLeche.Expr.bvarBRaw_forallE  Kernel_Expr.lean:613 *)
Theorem CL_Expr_bvarBRaw_forallE:
  !ty b. CL_Expr_bvarBRaw (CL_Expr_forallE ty b) =
    MAX (CL_Expr_bvarBRaw ty) (if CL_Expr_bvarBRaw b = CL_satRange then CL_satRange else CL_Expr_bvarBRaw b - 1)
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
        CL_bvarOfData_lt, CL_fvarOfData_lt, CL_max_lt_32768, CL_satPred_lt] >>
  simp [CL_toNat_max, CL_Expr_toNat_satPred, CL_bvarOfData_lt]
QED

(* Lean: ConLeche.Expr.bvarBRaw_letE  Kernel_Expr.lean:624 *)
Theorem CL_Expr_bvarBRaw_letE:
  !ty v b. CL_Expr_bvarBRaw (CL_Expr_letE ty v b) =
    MAX (MAX (CL_Expr_bvarBRaw ty) (CL_Expr_bvarBRaw v))
      (if CL_Expr_bvarBRaw b = CL_satRange then CL_satRange else CL_Expr_bvarBRaw b - 1)
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
        CL_bvarOfData_lt, CL_fvarOfData_lt, CL_max_lt_32768, CL_satPred_lt] >>
  simp [CL_toNat_max, CL_Expr_toNat_satPred, CL_bvarOfData_lt]
QED

(* Lean: ConLeche.Expr.bvarBRaw_proj  Kernel_Expr.lean:638 *)
Theorem CL_Expr_bvarBRaw_proj:
  !s i e. CL_Expr_bvarBRaw (CL_Expr_proj s i e) = CL_Expr_bvarBRaw e
Proof
  simp [CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
        CL_bvarOfData_lt, CL_fvarOfData_lt]
QED

(* Lean: ConLeche.Expr.instLawfulBEq  Kernel_Expr.lean:1345 *)
Theorem CL_Expr_instLawfulBEq:
  (!a. CL_Expr_beq a a) /\
  (!a b. CL_Expr_beq a b ==> a = b)
Proof
  simp [CL_Expr_beq_def]
QED
