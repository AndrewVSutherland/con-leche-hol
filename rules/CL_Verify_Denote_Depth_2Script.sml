Theory CL_Verify_Denote_Depth_2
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
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_Verify_Denote_1 CL_Verify_Denote_Depth_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_shiftFrom  Verify_Denote_Depth.lean:57 *)
Theorem CL_Verify_denote_shiftFrom:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    !p e d. p <= d ==> CL_Expr_WScoped d e ==>
      CL_Verify_denote acval env phi (d + 1) (CL_Expr_shiftFrom p e) =
      OPTION_MAP (\x. CL_Term_Term_liftN 1 x (d - p))
        (CL_Verify_denote acval env phi d e)
Proof
  let
    fun use_ih expr depth =
      qpat_assum ‘!y. CL_Expr_sizeB y < _ ==> _’ (qspec_then expr mp_tac) >>
      impl_tac >- (simp [CLT_sizeB_instantiate1, CL_Expr_sizeB_def] >> intLib.ARITH_TAC) >>
      disch_then (qspecl_then [‘p’,depth] mp_tac) >>
      impl_tac >- intLib.ARITH_TAC >>
      impl_tac >- (first_assum ACCEPT_TAC ORELSE
                   (irule CL_Expr_WScoped_instantiate1 >> simp [])) >>
      disch_then (SUBST1_TAC o REWRITE_RULE
        [numLib.ARITH_PROVE “(dd:num) + 1 + 1 = dd + 2”]);
    val open_body =
      qpat_assum ‘p <= d’ (fn h =>
        simp [GSYM (MATCH_MP CL_Expr_shiftFrom_instantiate1 h)]) >>
      ‘d + 1 - p = d - p + 1’ by intLib.ARITH_TAC;
    val normalize_cut =
      qpat_x_assum ‘d + 1 - p = d - p + 1’ (fn h => PURE_REWRITE_TAC [h]);
    val finish = simp [CL_Term_Term_liftN_def, CL_Verify_projNV_liftN];
    val binder =
      rename1 ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ >>
      open_body >> use_ih ‘ty’ ‘d’ >>
      use_ih ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ ‘d + 1’ >> normalize_cut >>
      Cases_on ‘CL_Verify_denote acval env phi d ty’ >> simp [] >>
      Cases_on ‘CL_Verify_denote acval env phi (d + 1)
        (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)’ >> finish;
  in
    rpt gen_tac >> disch_tac >>
    ‘!e p d. p <= d ==> CL_Expr_WScoped d e ==>
      CL_Verify_denote acval env phi (d + 1) (CL_Expr_shiftFrom p e) =
        OPTION_MAP (\x. CL_Term_Term_liftN 1 x (d - p))
          (CL_Verify_denote acval env phi d e)’ suffices_by metis_tac[] >>
    numLib.measureInduct_on ‘CL_Expr_sizeB e’ >>
    Cases_on ‘e’ >> rpt gen_tac >>
    simp [CL_Expr_WScoped_def] >> rpt strip_tac >>
    simp [CL_Expr_shiftFrom_def, CL_Verify_denote_def, CL_Term_Term_liftN_def]
    >- (BasicProvers.EVERY_CASE_TAC >> gvs [CL_Verify_denote_def] >> intLib.ARITH_TAC)
    >- (BasicProvers.EVERY_CASE_TAC >> simp [])
    >- (use_ih ‘C’ ‘d’ >> use_ih ‘C0’ ‘d’ >>
        Cases_on ‘CL_Verify_denote acval env phi d C’ >> simp [] >>
        Cases_on ‘CL_Verify_denote acval env phi d C0’ >> finish)
    >- binder
    >- binder
    >- (rename1 ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ >>
        open_body >> use_ih ‘ty’ ‘d’ >> use_ih ‘C0’ ‘d’ >>
        use_ih ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ ‘d + 1’ >> normalize_cut >>
        Cases_on ‘CL_Verify_denote acval env phi d ty’ >> simp [] >>
        Cases_on ‘CL_Verify_denote acval env phi d C0’ >> simp [] >>
        Cases_on ‘CL_Verify_denote acval env phi (d + 1)
          (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)’ >> finish)
    >- (Cases_on ‘C’ >> simp [CL_Verify_denote_def] >>
        BasicProvers.EVERY_CASE_TAC >>
        simp [CL_Term_Term_liftN_app, CL_Verify_natLitT_liftN, CL_Verify_charListT_liftN])
    >- (use_ih ‘C’ ‘d’ >>
        Cases_on ‘CL_Verify_denote acval env phi d C’ >> simp [] >>
        Cases_on ‘CL_Env_findProjQ env C0 n’ >> finish)
  end
QED
