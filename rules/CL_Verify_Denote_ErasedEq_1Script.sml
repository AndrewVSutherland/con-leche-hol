Theory CL_Verify_Denote_ErasedEq_1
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
  CL_Kernel_PropWhen_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_Verify_Level_1 CL_Verify_Level_2
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Verify_Denote_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_erasedEq  Verify_Denote_ErasedEq.lean:27 *)
Theorem CL_Verify_denote_erasedEq:
  !acval env phi e1 e2. CL_Expr_ErasedEq e1 e2 ==>
    !d. CL_Verify_denote acval env phi d e1 = CL_Verify_denote acval env phi d e2
Proof
  let
    fun use_ih lhs rhs depth =
      qpat_assum ‘!y. CL_Expr_sizeB y < _ ==> _’ (qspec_then lhs mp_tac) >>
      impl_tac >- (simp [CLT_sizeB_instantiate1, CL_Expr_sizeB_def] >> intLib.ARITH_TAC) >>
      disch_then (qspec_then rhs mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC ORELSE
        (irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_def])) >>
      disch_then (qspec_then depth assume_tac);
    val binder =
      use_ih ‘ty’ ‘ty'’ ‘d’ >>
      use_ih ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’
             ‘CL_Expr_instantiate1 body' (CL_Expr_fvar d ty') 0’ ‘d + 1’;
  in
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum ‘CL_Expr_ErasedEq _ _’ mp_tac >>
    qid_spec_tac ‘d’ >> qid_spec_tac ‘e2’ >>
    numLib.measureInduct_on ‘CL_Expr_sizeB e1’ >>
    Cases_on ‘e1’ >> Cases_on ‘e2’ >>
    rw [CL_Expr_ErasedEq_def, CL_Verify_denote_fvar] >>
    FIRST [
      rename1 ‘CL_Verify_denote _ _ _ d (CL_Expr_app f a) =
               CL_Verify_denote _ _ _ d (CL_Expr_app g b)’ >>
      use_ih ‘f’ ‘g’ ‘d’ >> use_ih ‘a’ ‘b’ ‘d’ >> simp [CL_Verify_denote_app],
      rename1 ‘CL_Verify_denote _ _ _ d (CL_Expr_lam ty body) =
               CL_Verify_denote _ _ _ d (CL_Expr_lam ty' body')’ >>
      binder >> simp [CL_Verify_denote_lam],
      rename1 ‘CL_Verify_denote _ _ _ d (CL_Expr_forallE ty body) =
               CL_Verify_denote _ _ _ d (CL_Expr_forallE ty' body')’ >>
      binder >> simp [CL_Verify_denote_forallE],
      rename1 ‘CL_Verify_denote _ _ _ d (CL_Expr_letE ty v body) =
               CL_Verify_denote _ _ _ d (CL_Expr_letE ty' v' body')’ >>
      binder >> use_ih ‘v’ ‘v'’ ‘d’ >> simp [CL_Verify_denote_letE],
      rename1 ‘CL_Verify_denote _ _ _ d (CL_Expr_proj _ _ e) =
               CL_Verify_denote _ _ _ d (CL_Expr_proj _ _ e')’ >>
      use_ih ‘e’ ‘e'’ ‘d’ >> simp [CL_Verify_denote_proj]]
  end
QED
