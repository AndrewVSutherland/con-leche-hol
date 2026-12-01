Theory CL_Verify_Denote_Lemmas_2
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
  CL_Kernel_CoreDefs_1 CL_Verify_Denote_1 CL_Verify_Denote_Lemmas_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_proj_tower  Verify_Denote_Lemmas.lean:249 *)
Theorem CL_Verify_denote_proj_tower:
  CL_Env_findProjQ env s i = SOME entry ==>
  CL_Verify_denote acval env phi d e = SOME ia ==>
  CL_Verify_denote acval env phi d (CL_Expr_proj s i e) =
  SOME (CL_Verify_projNV (i + 1) ia)
Proof
  strip_tac >> disch_tac >> asm_simp_tac bool_ss [Once CL_Verify_denote_def] >>
  simp[]
QED

(* Lean: ConLeche.Verify.DenoteSpine.snoc  Verify_Denote_Lemmas.lean:263 *)
Theorem CL_Verify_DenoteSpine_snoc:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  CL_Verify_denote acval env phi d a = SOME v ==>
  CL_Verify_DenoteSpine acval env phi d (ass ++ [a]) (vs ++ [v])
Proof
  map_every qid_spec_tac [`vs`, `ass`] >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp[] >> metis_tac[CL_Verify_DenoteSpine_nil, CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Verify.DenoteSpine.getD_read  Verify_Denote_Lemmas.lean:273 *)
Theorem CL_Verify_DenoteSpine_getD_read:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  !k. k < LENGTH ass ==>
      CL_Verify_denote acval env phi d (CL_List_getD ass k (CL_Expr_bvar 0)) =
      SOME (CL_List_getD vs k CL_Term_instInhabitedTerm)
Proof
  map_every qid_spec_tac [`vs`, `ass`] >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on `k` >>
  fs[CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED
