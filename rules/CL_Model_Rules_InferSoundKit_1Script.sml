Theory CL_Model_Rules_InferSoundKit_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvGuards_1
  CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1
  CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.wellDenoted_mkAppN_of_fit  Model_Rules_InferSoundKit.lean:59 *)
Theorem CL_Model_Rules_wellDenoted_mkAppN_of_fit:
  CL_SetTheory L ==>
  CL_Semantics_WellDenoted L sigma Ta ==>
  CL_Semantics_WellDenoted L rho f ==>
  (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
  L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L sigma Ta) ==>
  CL_Model_TeleFit L sigma Ta (MAP (CL_Semantics_interp L rho) vs) rest ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f vs) /\
  L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN f vs)) rest
Proof
  qid_spec_tac `rest` >> qid_spec_tac `sigma` >>
  qid_spec_tac `f` >> qid_spec_tac `Ta` >> Induct_on `vs`
  >- (simp [CL_Term_Term_mkAppN_def] >>
      metis_tac [CL_Model_teleFit_nil_inv]) >>
  simp [CL_Term_Term_mkAppN_def] >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_ :: _) _` mp_tac >>
  simp [Once CL_Model_TeleFit_cases] >> strip_tac >> gvs [] >>
  rename1 `CL_Model_TeleFit L (CL_Semantics_cons (CL_Semantics_interp L rho x) sigma) B _ rest` >>
  rename1 `CL_Semantics_WellDenoted L sigma (CL_Term_Term_pi A B)` >>
  qpat_assum `CL_SetTheory L` (fn st =>
    fs [MATCH_MP CL_Semantics_WellDenoted_pi st,
        MATCH_MP CL_Semantics_interp_pi st]) >>
  qpat_x_assum `!Ta f sigma rest. _` (qspecl_then
    [`B`, `CL_Term_Term_app f x`,
     `CL_Semantics_cons (CL_Semantics_interp L rho x) sigma`, `rest`] mp_tac) >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app] >>
  disch_then irule >> rpt conj_tac >>
  simp [] >>
  qpat_assum `CL_SetTheory L` (fn st =>
    let
      val args =
        [`CL_Semantics_interp L sigma A`, `CL_Semantics_interp L rho f`,
         `CL_Semantics_interp L rho x`,
         `\y. CL_Semantics_interp L (CL_Semantics_cons y sigma) B`]
      fun use_h th = mp_tac (Q.SPECL args (ISPEC (rand (concl st)) th))
    in
      use_h CL_SetModel_app_mem_piV >>
      use_h CL_SetModel_appliesTo_of_mem_piV >> simp []
    end)
QED
