Theory CL_Kernel_PropWhen_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PropWhen.holds_never  Kernel_PropWhen.lean:47 *)
Theorem CL_PropWhen_holds_never:
  !phi. ~CL_PropWhen_holds phi CL_PropWhen_never
Proof
  simp [CL_PropWhen_holds_def]
QED

(* Lean: ConLeche.PropWhen.isNever_iff  Kernel_PropWhen.lean:57 *)
Theorem CL_PropWhen_isNever_iff:
  !pw. CL_PropWhen_isNever pw <=> pw = CL_PropWhen_never
Proof
  Cases >> simp [CL_PropWhen_isNever_def]
QED

(* Lean: ConLeche.PropWhen.paramsDefined  Kernel_PropWhen.lean:60 *)
Definition CL_PropWhen_paramsDefined_def:
  (CL_PropWhen_paramsDefined params CL_PropWhen_never <=> T) /\
  (CL_PropWhen_paramsDefined params (CL_PropWhen_ifAllZero ps) <=>
    EVERY (\n. MEM n params) ps)
End

(* Lean: ConLeche.PropWhen.inter_nil  Kernel_PropWhen.lean:78 *)
Theorem CL_PropWhen_inter_nil:
  !p. CL_PropWhen_inter p (CL_PropWhen_ifAllZero []) = p
Proof
  Cases >> simp [CL_PropWhen_inter_def]
QED

(* Lean: ConLeche.PropWhen.holds_inter  Kernel_PropWhen.lean:82 *)
Theorem CL_PropWhen_holds_inter:
  !phi p q. CL_PropWhen_holds phi (CL_PropWhen_inter p q) <=>
    CL_PropWhen_holds phi p /\ CL_PropWhen_holds phi q
Proof
  gen_tac >> Cases >> Cases >>
  simp [CL_PropWhen_inter_def, CL_PropWhen_holds_def, EVERY_APPEND]
QED

(* Lean: ConLeche.PropWhen.inter_assoc  Kernel_PropWhen.lean:86 *)
Theorem CL_PropWhen_inter_assoc:
  !a b c. CL_PropWhen_inter (CL_PropWhen_inter a b) c =
    CL_PropWhen_inter a (CL_PropWhen_inter b c)
Proof
  Cases >> Cases >> Cases >> simp [CL_PropWhen_inter_def, APPEND_ASSOC]
QED

(* Lean: ConLeche.PropWhen.paramsDefined_inter_of  Kernel_PropWhen.lean:90 *)
Theorem CL_PropWhen_paramsDefined_inter_of:
  !params p q. CL_PropWhen_paramsDefined params p ==>
    CL_PropWhen_paramsDefined params q ==>
    CL_PropWhen_paramsDefined params (CL_PropWhen_inter p q)
Proof
  gen_tac >> Cases >> Cases >>
  simp [CL_PropWhen_inter_def, CL_PropWhen_paramsDefined_def, EVERY_APPEND]
QED

(* Lean: ConLeche.PropWhen.bindZ_ifAllZero  Kernel_PropWhen.lean:107 *)
Theorem CL_PropWhen_bindZ_ifAllZero:
  !f ps. CL_PropWhen_bindZ f (CL_PropWhen_ifAllZero ps) = CL_PropWhen_bindZ_go f ps
Proof
  simp [CL_PropWhen_bindZ_def]
QED

(* Lean: ConLeche.PropWhen.bindZ_go_append  Kernel_PropWhen.lean:117 *)
Theorem CL_PropWhen_bindZ_go_append:
  !g ps qs. CL_PropWhen_bindZ_go g (ps ++ qs) =
    CL_PropWhen_inter (CL_PropWhen_bindZ_go g ps) (CL_PropWhen_bindZ_go g qs)
Proof
  gen_tac >> Induct >>
  simp [CL_PropWhen_bindZ_go_def, CL_PropWhen_inter_assoc] >>
  gen_tac >> Cases_on `CL_PropWhen_bindZ_go g qs` >> simp [CL_PropWhen_inter_def]
QED

(* Lean: ConLeche.PropWhen.bindZ_inter  Kernel_PropWhen.lean:128 *)
Theorem CL_PropWhen_bindZ_inter:
  !g p q. CL_PropWhen_bindZ g (CL_PropWhen_inter p q) =
    CL_PropWhen_inter (CL_PropWhen_bindZ g p) (CL_PropWhen_bindZ g q)
Proof
  gen_tac >> Cases >> Cases >>
  simp [CL_PropWhen_bindZ_def, CL_PropWhen_inter_def, CL_PropWhen_bindZ_go_append] >>
  rename1 `CL_PropWhen_inter (CL_PropWhen_bindZ_go g ps) CL_PropWhen_never` >>
  Cases_on `CL_PropWhen_bindZ_go g ps` >> simp [CL_PropWhen_inter_def]
QED
