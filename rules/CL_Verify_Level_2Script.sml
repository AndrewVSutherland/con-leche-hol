Theory CL_Verify_Level_2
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
  CL_Verify_Level_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.EvalEqList  Verify_Level.lean:203 *)
Definition CL_Level_EvalEqList_def:
  (CL_Level_EvalEqList phi [] [] <=> T) /\
  (CL_Level_EvalEqList phi (u :: us) (v :: vs) <=>
     CL_Level_eval phi u = CL_Level_eval phi v /\ CL_Level_EvalEqList phi us vs) /\
  (CL_Level_EvalEqList phi _ _ <=> F)
End

(* Lean: ConLeche.Level.isEquivList_sound  Verify_Level.lean:209 *)
Theorem CL_Level_isEquivList_sound:
  !us vs. CL_Level_isEquivList us vs = SOME T ==> !phi. CL_Level_EvalEqList phi us vs
Proof
  Induct_on `us` >> Cases_on `vs` >>
  simp [CL_Level_isEquivList_def, CL_Level_EvalEqList_def] >>
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Level_bind_and_some_true) >>
  metis_tac [CL_Level_isEquiv_sound]
QED

(* Lean: ConLeche.Level.substFn_congr  Verify_Level.lean:219 *)
Theorem CL_Level_substFn_congr:
  !phi ks us vs. CL_Level_EvalEqList phi us vs ==> CL_Level_substFn phi ks us = CL_Level_substFn phi ks vs
Proof
  gen_tac >> Induct_on `ks` >> Cases_on `us` >> Cases_on `vs` >>
  simp [CL_Level_EvalEqList_def, FUN_EQ_THM, CL_Level_substFn_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Level.eval_ext  Verify_Level.lean:243 *)
Theorem CL_Level_eval_ext:
  !ps u. CL_Level_allParamsDefined ps u ==>
    !phi1 phi2. (!p. MEM p ps ==> phi1 p = phi2 p) ==> CL_Level_eval phi1 u = CL_Level_eval phi2 u
Proof
  gen_tac >> Induct_on `u` >>
  rw [CL_Level_allParamsDefined_def, CL_Level_eval_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Level.substFn_map_subst  Verify_Level.lean:262 *)
Theorem CL_Level_substFn_map_subst:
  !phi ks vs ks' ws p. LENGTH ws = LENGTH ks' ==> MEM p ks' ==>
    CL_Level_substFn phi ks' (MAP (CL_Level_subst ks vs) ws) p =
    CL_Level_substFn (CL_Level_substFn phi ks vs) ks' ws p
Proof
  ntac 3 gen_tac >> Induct_on `ks'` >> Cases_on `ws` >>
  simp [CL_Level_substFn_def, CL_Level_eval_subst] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs []
QED

(* Lean: ConLeche.Level.substFn_ext  Verify_Level.lean:298 *)
Theorem CL_Level_substFn_ext:
  !phi1 phi2 ps. (!p. MEM p ps ==> phi1 p = phi2 p) ==>
    !ks' ws. (!u. MEM u ws ==> CL_Level_allParamsDefined ps u) ==>
      LENGTH ws = LENGTH ks' ==>
      !p. MEM p ks' ==> CL_Level_substFn phi1 ks' ws p = CL_Level_substFn phi2 ks' ws p
Proof
  ntac 3 gen_tac >> strip_tac >> Induct_on `ks'` >> Cases_on `ws` >>
  simp [CL_Level_substFn_def] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs [] >>
  metis_tac [CL_Level_eval_ext]
QED

(* Lean: ConLeche.Level.substFn_of_evalEqList  Verify_Level.lean:328 *)
Theorem CL_Level_substFn_of_evalEqList:
  !phi ks us us'. CL_Level_EvalEqList phi us us' ==>
    !p. CL_Level_substFn phi ks us p = CL_Level_substFn phi ks us' p
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Level_substFn_congr) >>
  simp [FUN_EQ_THM]
QED
