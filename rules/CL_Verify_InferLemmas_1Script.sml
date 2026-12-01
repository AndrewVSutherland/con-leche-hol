Theory CL_Verify_InferLemmas_1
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
  CL_Kernel_ExprOps_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.WScoped.getAppFn  Verify_InferLemmas.lean:296 *)
Theorem CL_Expr_WScoped_getAppFn:
  !d e. CL_Expr_WScoped d e ==> CL_Expr_WScoped d (CL_Expr_getAppFn e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_getAppFn_def] >>
  fs [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.getD_mem  Verify_InferLemmas.lean:394 *)
Theorem CL_getD_mem:
  !l i dflt. i < LENGTH l ==> MEM (CL_List_getD l i dflt) l
Proof
  rpt strip_tac >>
  `oEL i l = SOME (EL i l)` by simp [oEL_EQ_EL] >>
  simp [CL_List_getD_def, CL_Option_getD_def, EL_MEM]
QED

(* Lean: ConLeche.Expr.WScoped.getAppArgs  Verify_InferLemmas.lean:405 *)
Theorem CL_Expr_WScoped_getAppArgs:
  !d e. CL_Expr_WScoped d e ==>
    !x. MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_WScoped d x
Proof
  gen_tac >> Induct >> simp [CL_Expr_getAppArgs_def, MEM_APPEND] >>
  rw [CL_Expr_WScoped_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.mkAppN  Verify_InferLemmas.lean:418 *)
Theorem CL_Expr_WScoped_mkAppN:
  !d xs f. CL_Expr_WScoped d f ==>
    (!x. MEM x xs ==> CL_Expr_WScoped d x) ==>
    CL_Expr_WScoped d (CL_Expr_mkAppN f xs)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >>
  qpat_x_assum `!f. CL_Expr_WScoped d f ==> _` irule >>
  simp [CL_Expr_WScoped_def] >> metis_tac [MEM]
QED

(* Lean: ConLeche.looseBVarsBounded_getAppArgs  Verify_InferLemmas.lean:430 *)
Theorem CL_looseBVarsBounded_getAppArgs:
  !k e. CL_Expr_looseBVarsBounded k e ==>
    !x. MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_looseBVarsBounded k x
Proof
  gen_tac >> Induct >> simp [CL_Expr_getAppArgs_def, MEM_APPEND] >>
  rw [CL_Expr_looseBVarsBounded_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.mkAppN_append_one  Verify_InferLemmas.lean:444 *)
Theorem CL_Expr_mkAppN_append_one:
  !f l a. CL_Expr_mkAppN f (l ++ [a]) = CL_Expr_app (CL_Expr_mkAppN f l) a
Proof
  Induct_on `l` >> simp [CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Expr.mkAppN_getApp  Verify_InferLemmas.lean:450 *)
Theorem CL_Expr_mkAppN_getApp:
  !e. CL_Expr_mkAppN (CL_Expr_getAppFn e) (CL_Expr_getAppArgs e) = e
Proof
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_getAppFn_def,
    CL_Expr_getAppArgs_def, CL_Expr_mkAppN_append_one]
QED

(* Lean: ConLeche.andRescueSlots_inv  Verify_InferLemmas.lean:1638 *)
Theorem CL_andRescueSlots_inv:
  !env ctor nP. CL_andRescueSlots env ctor nP ==>
    !j. j < 2 ==> ?e : CL_ProjEntry.
      CL_Env_findProjQ env CL_andName j = SOME e /\
      e.ctor = ctor /\ e.numParams = nP /\ e.numFields = 2
Proof
  simp [CL_andRescueSlots_def, CL_andRescueSlotsOf_def, EVERY_MEM,
        MEM_COUNT_LIST] >>
  rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >>
  Cases_on `CL_Env_findProjQ env CL_andName j` >> simp []
QED

(* Lean: ConLeche.projEntry_body_wf  Verify_InferLemmas.lean:2177 *)
Theorem CL_projEntry_body_wf:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
      ~CL_Expr_hasFvar entry.body /\
      CL_Expr_allLevelParamsDefined entry.levelParams entry.body /\
      CL_Expr_constsResolve env entry.body /\
      CL_Expr_looseBVarsBounded (entry.numParams + 1) entry.body
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_Env_findProjQ_some) >>
  drule_all CL_EnvWF_table >>
  simp [CL_TableWF_def] >> strip_tac >>
  `oEL i tbl.bodies = SOME (EL i tbl.bodies)` by fs [oEL_EQ_EL] >>
  first_x_assum (drule_then strip_assume_tac) >>
  gvs [CL_ProjTable_entry_def, CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.projEntry_body_hasFvar  Verify_InferLemmas.lean:2194 *)
Theorem CL_projEntry_body_hasFvar:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
      !us. ~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)
Proof
  simp [CL_Expr_hasFvar_instantiateLevelParams] >>
  metis_tac [CL_projEntry_body_wf]
QED

(* Lean: ConLeche.projEntry_body_looseBVars  Verify_InferLemmas.lean:2202 *)
Theorem CL_projEntry_body_looseBVars:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
      !us. CL_Expr_looseBVarsBounded (entry.numParams + 1)
        (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)
Proof
  simp [CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  metis_tac [CL_projEntry_body_wf]
QED

(* Lean: ConLeche.ProjEntry.typeAt_eq_instSpine  Verify_InferLemmas.lean:2212 *)
Theorem CL_ProjEntry_typeAt_eq_instSpine:
  !(entry:CL_ProjEntry) us targs. LENGTH targs = entry.numParams ==>
    !pe. CL_ProjEntry_typeAt entry us targs pe =
      CL_Expr_instSpine (targs ++ [pe]) entry.numParams
        (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)
Proof
  rpt strip_tac >> rw [CL_ProjEntry_typeAt_def] >>
  mp_tac (Q.SPECL [`targs ++ [pe]`,
    `CL_Expr_instantiateLevelParams entry.levelParams us entry.body`]
    CL_instantiateList_reverse_eq_instSpine) >>
  simp [REVERSE_APPEND]
QED

(* Lean: ConLeche.projEntry_typeAt_WScoped  Verify_InferLemmas.lean:2239 *)
Theorem CL_projEntry_typeAt_WScoped:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
      !us d targs. LENGTH targs = entry.numParams ==>
        !pe. (!a. MEM a targs ==> CL_Expr_WScoped d a) ==>
          CL_Expr_WScoped d pe ==>
          CL_Expr_WScoped d (CL_ProjEntry_typeAt entry us targs pe)
Proof
  rw [CL_ProjEntry_typeAt_eq_instSpine] >>
  irule CL_instSpine_WScoped >> simp [MEM_APPEND] >>
  metis_tac [CL_Expr_WScoped_of_not_hasFvar, CL_projEntry_body_hasFvar]
QED

(* Lean: ConLeche.projEntry_typeAt_looseBVars  Verify_InferLemmas.lean:2253 *)
Theorem CL_projEntry_typeAt_looseBVars:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
      !us targs. LENGTH targs = entry.numParams ==>
        !pe. (!a. MEM a targs ==> CL_Expr_looseBVarsBounded 0 a) ==>
          CL_Expr_looseBVarsBounded 0 pe ==>
          CL_Expr_looseBVarsBounded 0 (CL_ProjEntry_typeAt entry us targs pe)
Proof
  rw [CL_ProjEntry_typeAt_eq_instSpine] >>
  mp_tac (Q.SPECL [`targs ++ [pe]`,
    `CL_Expr_instantiateLevelParams entry.levelParams us entry.body`]
    CL_instSpine_closed) >>
  simp [MEM_APPEND] >> metis_tac [CL_projEntry_body_looseBVars]
QED
