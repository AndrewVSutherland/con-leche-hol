Theory CL_Verify_Denote_Shift_2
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Term_Syntax_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
  CL_Kernel_PropWhen_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_Verify_Denote_VClosed_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_Verify_Abstract_1 CL_Verify_Denote_1 CL_Verify_Denote_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem denote_closed_bvarsBelow[local]:
  CL_Term_Term_Closed v ==> CL_Term_Term_bvarsBelow d v
Proof
  rw [CL_Term_Term_Closed_def] >>
  irule CL_Term_Term_bvarsBelow_mono >> qexists_tac `0` >> simp []
QED

Theorem denote_closed_app[local]:
  CL_Term_Term_Closed f /\ CL_Term_Term_Closed a ==>
  CL_Term_Term_Closed (CL_Term_Term_app f a)
Proof
  simp [CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Verify.denote_bvarsBelow  Verify_Denote_Shift.lean:69 *)
Theorem CL_Verify_denote_bvarsBelow:
  !cval env phi. (!n psi. CL_Term_Term_Closed (cval n psi)) ==>
    !d e. CL_Expr_WScoped d e ==> CL_Expr_looseBVarsBounded 0 e ==>
      !v. CL_Verify_denote cval env phi d e = SOME v ==>
        CL_Term_Term_bvarsBelow d v
Proof
  qsuff_tac `!cval env phi d e. (!n psi. CL_Term_Term_Closed (cval n psi)) ==>
    CL_Expr_WScoped d e ==> CL_Expr_looseBVarsBounded 0 e ==>
    !v. CL_Verify_denote cval env phi d e = SOME v ==> CL_Term_Term_bvarsBelow d v`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs [CL_Verify_denote_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Term_Term_bvarsBelow_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs [CL_Term_Term_bvarsBelow_def] >>
  rpt conj_tac >>
  FIRST_PROVE [irule denote_closed_bvarsBelow >>
               simp [CL_Verify_natLitT_closed, CL_Verify_charListT_closed, denote_closed_app],
         irule CL_Verify_projNV_bvarsBelow >> simp [],
         metis_tac [CL_Expr_WScoped_instantiate1,
            GEN_ALL (SIMP_RULE (srw_ss()) []
              (Q.SPECL [`depth`, `dom`, `body`, `0`] CL_looseBVarsBounded_instantiate1))] ]
QED
