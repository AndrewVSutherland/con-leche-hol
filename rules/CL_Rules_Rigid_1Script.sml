Theory CL_Rules_Rigid_1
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.IsRigid  Rules_Rigid.lean:23 *)
Definition CL_Rules_IsRigid_def:
  (CL_Rules_IsRigid (CL_Expr_forallE a b) <=> T) /\
  (CL_Rules_IsRigid (CL_Expr_sort u) <=> T) /\
  (CL_Rules_IsRigid e <=> F)
End

(* Lean: ConLeche.Rules.IsRigid.getAppFn  Rules_Rigid.lean:29 *)
Theorem CL_Rules_IsRigid_getAppFn:
  !e. CL_Rules_IsRigid e ==> CL_Expr_getAppFn e = e
Proof
  Cases >> simp [CL_Rules_IsRigid_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Rules.IsRigid.not_const  Rules_Rigid.lean:32 *)
Theorem CL_Rules_IsRigid_not_const:
  !e. CL_Rules_IsRigid e ==> !c us. CL_Expr_getAppFn e <> CL_Expr_const c us
Proof
  Cases >> simp [CL_Rules_IsRigid_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Rules.Infer.sort_of_rigid  Rules_Rigid.lean:36 *)
Theorem CL_Rules_Infer_sort_of_rigid:
  !env g d e t. CL_Rules_Infer env g d e t ==> CL_Rules_IsRigid e ==>
    ?u. t = CL_Expr_sort u
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Rules_IsRigid_def] >>
  simp [Once (List.nth (CONJUNCTS (SPEC_ALL CL_Rules_Red_cases), 6))] >>
  metis_tac []
QED

Theorem rigid_unfold_none[local]:
  !env e. CL_Rules_IsRigid e ==> CL_unfoldDefinition env e = NONE
Proof
  gen_tac >> Cases >>
  simp [CL_Rules_IsRigid_def, CL_unfoldDefinition_def, CL_Expr_getAppFn_def]
QED

Theorem rigid_rescue_impossible[local]:
  !env g d major tm tmaj c us.
    CL_Rules_Infer env g d major tm /\
    (CL_Rules_IsRigid tm ==> tmaj = tm) /\
    CL_Expr_getAppFn tmaj = CL_Expr_const c us ==>
    ~CL_Rules_IsRigid major
Proof
  rpt strip_tac >> drule_all CL_Rules_Infer_sort_of_rigid >>
  strip_tac >> gvs [CL_Rules_IsRigid_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Rules.Red.rigid  Rules_Rigid.lean:44 *)
Theorem CL_Rules_Red_rigid:
  !env d e e'. CL_Rules_Red env d e e' ==> CL_Rules_IsRigid e ==> e' = e
Proof
  gen_tac >>
  let
    val ind = Q.SPEC `env` CL_Rules_Red_strongind
    val others = tl (fst (strip_forall (concl ind)))
    fun trivial p = list_mk_abs (map genvar (fst (strip_fun (type_of p))), T)
    val specialized = SPECL
      (``\(d:num) (e:CL_Expr) e'. CL_Rules_IsRigid e ==> e' = e`` ::
       map trivial others) ind
  in
    match_mp_tac (SIMP_RULE (srw_ss()) [] specialized)
  end >>
  rpt conj_tac >> rw [CL_Rules_IsRigid_def] >>
  metis_tac [rigid_unfold_none, optionTheory.NOT_SOME_NONE,
             CL_Rules_IsRigid_not_const, rigid_rescue_impossible]
QED
