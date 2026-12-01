Theory CL_SetTheory_Derive_Sep_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_SetTheory_Derive_Empty_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem sep_image_law[local]:
  CL_SetTheory L ==>
  !f a z. L.Mem z (L.image f a) <=> (?w. L.Mem w a /\ z = f w)
Proof
  simp [CL_SetTheory_def]
QED

Theorem sep_ext_law[local]:
  CL_SetTheory L ==> !a b. (!z. L.Mem z a <=> L.Mem z b) ==> a = b
Proof
  simp [CL_SetTheory_def]
QED

Theorem sep_empty_law[local]:
  CL_SetTheory L ==> !z. ~L.Mem z (CL_SetTheory_empty L)
Proof
  strip_tac >>
  `?e. !z. ~L.Mem z e` suffices_by
    (disch_then (mp_tac o SELECT_RULE) >> simp [CL_SetTheory_empty_def]) >>
  fs [CL_SetTheory_def, CL_IsTGUniverse_def] >>
  `L.Mem (L.univChain 0) (L.univChain 1)` by metis_tac [arithmeticTheory.ADD_CLAUSES] >>
  `?y. L.Mem y (L.univChain 1) /\
       ~(?z. L.Mem z y /\ L.Mem z (L.univChain 1))` by metis_tac [] >>
  qexists_tac `y` >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.mem_sep  SetTheory_Derive_Sep.lean:31 *)
Theorem CL_SetTheory_mem_sep:
  !L a z p. CL_SetTheory L ==>
    (L.Mem z (CL_SetTheory_sep L a p) <=> L.Mem z a /\ p z)
Proof
  rpt gen_tac >> disch_tac >>
  drule_then assume_tac sep_image_law >>
  Cases_on `?x. L.Mem x a /\ p x`
  >- (qpat_x_assum `?x. L.Mem x a /\ p x`
        (fn th => assume_tac (SELECT_RULE th) >> assume_tac th) >>
      asm_simp_tac bool_ss [CL_SetTheory_sep_def] >>
      eq_tac >> strip_tac
      >- (gvs [] >> IF_CASES_TAC >> gvs []) >>
      qexists_tac `z` >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss [CL_SetTheory_sep_def] >>
  metis_tac [sep_empty_law]
QED

(* Lean: ConLeche.SetTheory.sep_subset  SetTheory_Derive_Sep.lean:49 *)
Theorem CL_SetTheory_sep_subset:
  !L a p. CL_SetTheory L ==>
    CL_SetTheory_Subset L (CL_SetTheory_sep L a p) a
Proof
  simp [CL_SetTheory_Subset_def] >> metis_tac [CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.image_congr  SetTheory_Derive_Sep.lean:52 *)
Theorem CL_SetTheory_image_congr:
  !L a f g. CL_SetTheory L ==>
    (!x. L.Mem x a ==> f x = g x) ==>
    L.image f a = L.image g a
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  drule_then assume_tac sep_image_law >>
  drule_then irule sep_ext_law >> asm_simp_tac bool_ss [] >>
  metis_tac []
QED
