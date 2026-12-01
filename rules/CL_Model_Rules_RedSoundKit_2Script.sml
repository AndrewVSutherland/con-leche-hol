Theory CL_Model_Rules_RedSoundKit_2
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
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1
  CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1
  CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.ProjAV.congrV  Model_Rules_RedSoundKit.lean:300 *)
Theorem CL_Model_Rules_ProjAV_congrV:
  !L i e e' sigma. CL_SetTheory L ==>
    CL_Semantics_interp L sigma e = CL_Semantics_interp L sigma e' ==> CL_Semantics_WellDenoted L sigma e' ==>
    CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e) ==> CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e')
Proof
  ACCEPT_TAC CL_Model_Rules_ProjAV_congr
QED

(* Lean: ConLeche.Model.Rules.ProjAV.hoistV  Model_Rules_RedSoundKit.lean:306 *)
Theorem CL_Model_Rules_ProjAV_hoistV:
  !L i e sigma. CL_SetTheory L ==> CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e) ==> CL_Semantics_WellDenoted L sigma e
Proof
  ACCEPT_TAC CL_Model_Rules_ProjAV_hoist
QED

(* Lean: ConLeche.Model.Rules.ProjAV.interp_congr  Model_Rules_RedSoundKit.lean:311 *)
Theorem CL_Model_Rules_ProjAV_interp_congr:
  !L i e e' sigma. CL_SetTheory L ==> CL_Semantics_interp L sigma e = CL_Semantics_interp L sigma e' ==>
    CL_Semantics_interp L sigma (CL_Verify_projNV i e) = CL_Semantics_interp L sigma (CL_Verify_projNV i e')
Proof
  rw [CL_Semantics_projNV_interp]
QED

(* Lean: ConLeche.Model.Rules.betaV  Model_Rules_RedSoundKit.lean:321 *)
Theorem CL_Model_Rules_betaV:
  !L A b a rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) ==> CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) <> CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) = CL_Semantics_interp L rho (CL_Term_Term_inst b a 0) /\
    CL_Semantics_WellDenoted L rho (CL_Term_Term_inst b a 0)
Proof
  rpt strip_tac >> metis_tac [CL_Semantics_WellDenoted_beta]
QED

(* Lean: ConLeche.Model.Rules.mkAppN_of_fitA  Model_Rules_RedSoundKit.lean:332 *)
Theorem CL_Model_Rules_mkAppN_of_fitA:
  !L rho vs Ta f rest. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho Ta ==> CL_Semantics_WellDenoted L rho f ==> (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho Ta) ==> CL_Model_TeleFitPA L rho Ta vs rest ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f vs) /\ L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN f vs)) (CL_Semantics_interp L rho rest)
Proof
  gen_tac >> gen_tac >> Induct_on `vs`
  >- simp [CL_Term_Term_mkAppN_def, Once CL_Model_TeleFitPA_cases]
  >> rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> disch_tac >>
  strip_tac >> disch_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _` mp_tac >>
  simp [Once CL_Model_TeleFitPA_cases] >> strip_tac >> gvs [] >>
  `CL_Semantics_WellDenoted L rho h /\
   (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x)` by fs [] >>
  qpat_x_assum `CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B)` mp_tac >>
  simp [CL_Semantics_WellDenoted_pi] >> strip_tac >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_inst B h 0)` by
    (simp [CL_Semantics_WellDenoted_inst0] >> metis_tac []) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app f h)` by
    metis_tac [CL_Semantics_WellDenoted_app_of] >>
  `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f h))
       (CL_Semantics_interp L rho (CL_Term_Term_inst B h 0))` by
    (simp [CL_Semantics_interp_app, CL_Semantics_interp_inst0] >>
     qspecl_then [`L`, `CL_Semantics_interp L rho A`, `CL_Semantics_interp L rho f`,
       `CL_Semantics_interp L rho h`, `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B`]
       mp_tac CL_SetModel_app_mem_piV >>
     simp [GSYM CL_Semantics_interp_pi]) >>
  simp [CL_Term_Term_mkAppN_def] >>
  qpat_x_assum `!Ta f rest. _` (qspecl_then [`CL_Term_Term_inst B h 0`, `CL_Term_Term_app f h`, `rest`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.Rules.mkAppN_head  Model_Rules_RedSoundKit.lean:365 *)
Theorem CL_Model_Rules_mkAppN_head:
  !L rho ass f. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f ass) ==> CL_Semantics_WellDenoted L rho f
Proof
  gen_tac >> gen_tac >> Induct_on `ass`
  >- simp [CL_Term_Term_mkAppN_def]
  >> simp [CL_Term_Term_mkAppN_def] >>
  metis_tac [CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Semantics.WellDenoted.app_fn  Model_Rules_RedSoundKit.lean:385 *)
Theorem CL_Semantics_WellDenoted_app_fn:
  !L rho f x. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_app f x) ==> CL_Semantics_WellDenoted L rho f
Proof
  rw [CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Semantics.WellDenoted.app_arg  Model_Rules_RedSoundKit.lean:389 *)
Theorem CL_Semantics_WellDenoted_app_arg:
  !L rho f x. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_app f x) ==> CL_Semantics_WellDenoted L rho x
Proof
  rw [CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Semantics.WellDenoted.app_clause  Model_Rules_RedSoundKit.lean:393 *)
Theorem CL_Semantics_WellDenoted_app_clause:
  !L rho f x. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_app f x) ==> CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho x)
Proof
  rw [CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Semantics.WellDenoted.pi_dom  Model_Rules_RedSoundKit.lean:398 *)
Theorem CL_Semantics_WellDenoted_pi_dom:
  !L rho A B. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) ==>
    CL_Model_WellDenotedTy L rho A
Proof
  rw [CL_Semantics_WellDenoted_pi, CL_Model_WellDenotedTy_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted.pi_body  Model_Rules_RedSoundKit.lean:402 *)
Theorem CL_Semantics_WellDenoted_pi_body:
  !L rho A B. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) ==>
    !x. L.Mem x (CL_Semantics_interp L rho A) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B
Proof
  rw [CL_Semantics_WellDenoted_pi]
QED

(* Lean: ConLeche.Semantics.WellDenoted.pi_fib  Model_Rules_RedSoundKit.lean:407 *)
Theorem CL_Semantics_WellDenoted_pi_fib:
  !L rho A B. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) ==>
    !x. L.Mem x (CL_Semantics_interp L rho A) ==> CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)
Proof
  rw [CL_Semantics_WellDenoted_pi]
QED

(* Lean: ConLeche.Semantics.WellDenoted.lam_dom  Model_Rules_RedSoundKit.lean:413 *)
Theorem CL_Semantics_WellDenoted_lam_dom:
  !L rho A b. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) ==>
    CL_Model_WellDenotedTy L rho A
Proof
  rw [CL_Semantics_WellDenoted_lam, CL_Model_WellDenotedTy_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted.lam_body  Model_Rules_RedSoundKit.lean:417 *)
Theorem CL_Semantics_WellDenoted_lam_body:
  !L rho A b. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) ==>
    !x. L.Mem x (CL_Semantics_interp L rho A) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) b
Proof
  rw [CL_Semantics_WellDenoted_lam]
QED
