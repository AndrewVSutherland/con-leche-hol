Theory CL3_Model_Inductives_StructRecKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Subst_1 CLT_Term_Syntax
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Interp CL_Verify_Denote_IndFrame_1 CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1 CL_SetModel_Ops_3 CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CL_Semantics_Interp_1 CL_SetModel_Ops_2 CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Graphs_1 CLT_Kernel_Level CL_Verify_Level_2 CLT_Verify_Level
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Interp_1 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Model_IndTele_1 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Verify_Level_1 CL3_Model_Inductives_StructRecKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.openPisAtFvars_of_stripPis_isSome  Model_Inductives_StructRecKit.lean:313 *)
Theorem CL_Model_openPisAtFvars_of_stripPis_isSome:
  !(n:num) (e:CL_Expr) (d:num).
    IS_SOME (CL_Expr_stripPis n e) ==>
    (?(fvs:CL_Expr list) (oo:CL_Expr). CL_openPisAtFvars n e d = SOME (fvs, oo))
Proof
Induct >> simp [CL_openPisAtFvars_def] >> Cases >>
  simp [CL_Expr_stripPis_def, CL_openPisAtFvars_def, IS_SOME_MAP] >>
  rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `CL_openPisAtFvars n (CL_Expr_instantiate1 bod fv 0) dep` >>
  `IS_SOME (CL_Expr_stripPis n (CL_Expr_instantiate1 bod fv 0))`
    by (irule CL_Expr_stripPis_instantiate1_isSome >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `!e d. _` (qspecl_then [`CL_Expr_instantiate1 bod fv 0`, `dep`] mp_tac) >>
  simp [] >> rpt strip_tac >> simp []
QED

(* Lean: ConLeche.Model.mkPisAV_append  Model_Inductives_StructRecKit.lean:334 *)
Theorem CL_Model_mkPisAV_append:
  !(l1:CL_Term_Term list) (l2:CL_Term_Term list) (b:CL_Term_Term).
    CL_Semantics_mkPisAV (l1 ++ l2) b = CL_Semantics_mkPisAV l1 (CL_Semantics_mkPisAV l2 b)
Proof
Induct >> simp [CL_Semantics_mkPisAV_def]
QED

(* Lean: ConLeche.Model.consList_apply_lt  Model_Inductives_StructRecKit.lean:343 *)
Theorem CL_Model_consList_apply_lt:
  !(ass:'V list) (sigma:num -> 'V) (k:num).
    k < LENGTH ass ==>
    CL_Semantics_consList ass sigma k = CL_Option_getD (oEL (LENGTH ass - 1 - k) ass) (sigma 0)
Proof
Induct >> simp [CL_Semantics_consList_def] >> rpt strip_tac >>
  rename1 `k < SUC (LENGTH xs)` >>
  Cases_on `k < LENGTH xs`
  >- (first_x_assum (qspecl_then [`CL_Semantics_cons h sigma`, `k`] mp_tac) >>
      `LENGTH xs - 1 - k < LENGTH xs` by decide_tac >>
      `LENGTH xs - k = SUC (LENGTH xs - 1 - k)` by decide_tac >>
      simp [oEL_def, oEL_THM, CL_Option_getD_def]) >>
  `k = LENGTH xs` by decide_tac >> gvs [oEL_def, CL_Option_getD_def] >>
  qspecl_then [`xs`, `CL_Semantics_cons h sigma`, `0`] mp_tac CL_Semantics_consList_apply_add >>
  simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.opening_vars_at  Model_Inductives_StructRecKit.lean:374 *)
Theorem CL_Model_opening_vars_at:
  !(n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    LENGTH fvs = n /\
    (!(k:num) (x:CL_Expr). oEL k fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (d + k) ty)) /\
    (!(a:CL_Expr). MEM a fvs ==> CL_Expr_looseBVarsBounded 0 a)
Proof
rpt gen_tac >> disch_tac >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  drule_then assume_tac CL_openPisAtFvars_index >> simp [] >>
  simp [MEM_EL, PULL_EXISTS] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`n'`, `EL n' fvs`] mp_tac) >>
  simp [oEL_EQ_EL] >> strip_tac >> gvs [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.mkLamsAV_fold_graded  Model_Inductives_StructRecKit.lean:399 *)
Theorem CL_Model_mkLamsAV_fold_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(lds:CL_Term_Term list) (b:CL_Term_Term) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkLamsAV lds b) ==>
       CL_Semantics_SpineFit L rho lds ass ==>
       FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (CL_Semantics_mkLamsAV lds b)) ass =
         CL_Semantics_interp L (CL_Semantics_consList ass rho) b)
Proof
  gen_tac >> disch_tac >> Induct >> rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
        CL_Semantics_mkLamsAV_def, CL_Semantics_WellDenoted_lam,
        CL_Semantics_interp_lam, CL_SetModel_app_lamV] >>
  rpt strip_tac
QED

(* Lean: ConLeche.Model.mkAppN_wellDenoted_of_lam  Model_Inductives_StructRecKit.lean:417 *)
Theorem CL_Model_mkAppN_wellDenoted_of_lam:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(lds:CL_Term_Term list) (b:CL_Term_Term) (f:CL_Term_Term) (args:CL_Term_Term list) (rho:num -> 'V) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L rho f ==>
       (!(a:CL_Term_Term). MEM a args ==> CL_Semantics_WellDenoted L rho a) ==>
       CL_Semantics_WellDenoted L sigma (CL_Semantics_mkLamsAV lds b) ==>
       CL_Semantics_interp L rho f = CL_SetTheory_pt L \/
       CL_Semantics_interp L rho f = CL_Semantics_interp L sigma (CL_Semantics_mkLamsAV lds b) ==>
       CL_Semantics_SpineFit L sigma lds (MAP (CL_Semantics_interp L rho) args) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args))
Proof
  gen_tac >> disch_tac >> Induct >> rpt gen_tac >> Cases_on `args` >>
  simp [CL_Semantics_SpineFit_def, CL_Term_Term_mkAppN_def,
        CL_Term_Term_mkAppN_cons, CL_Semantics_mkLamsAV_def,
        CL_Semantics_WellDenoted_lam] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> disch_tac >> strip_tac >>
  rename1 `CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN (CL_Term_Term_app f a) args)` >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons (CL_Semantics_interp L rho a) sigma) ds _` >>
  first_x_assum (qspecl_then
    [`b`, `CL_Term_Term_app f a`, `args`, `rho`, `CL_Semantics_cons (CL_Semantics_interp L rho a) sigma`]
    irule) >>
  qpat_x_assum `_ = CL_SetTheory_pt L \/ _` strip_assume_tac >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app,
        CL_Semantics_interp_lam, CL_SetModel_appliesTo_pt, CL_SetModel_appliesTo_lamV,
        CL_SetTheory_app_pt, CL_SetModel_app_lamV] >>
  qexistsl_tac [`b`, `sigma`] >> simp []
QED

(* Lean: ConLeche.Model.spineFit_of_chain'  Model_Inductives_StructRecKit.lean:468 *)
Theorem CL_Model_spineFit_of_chain':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (ws:CL_Term_Term list) (sigma:num -> 'V) (rho:num -> 'V).
       LENGTH ws = LENGTH Ds ==>
       (!(n:num).
          n < LENGTH Ds ==>
          L.Mem (CL_Semantics_interp L rho (CL_List_getD ws n CL_Term_instInhabitedTerm))
            (CL_Semantics_interp L (CL_Model_consN (MAP (CL_Semantics_interp L rho) (TAKE n ws)) sigma)
               (CL_List_getD (REVERSE Ds) (LENGTH Ds - 1 - n) CL_Term_instInhabitedTerm))) ==>
       CL_Semantics_SpineFit L sigma Ds (MAP (CL_Semantics_interp L rho) ws))
Proof
  gen_tac >> disch_tac >> Induct >> rpt gen_tac >> Cases_on `ws` >>
  simp [CL_Semantics_SpineFit_def] >> rpt strip_tac
  >- (qpat_x_assum `!n:num. _` (qspec_then `0` mp_tac) >>
      simp [CL_List_getD_def, oEL_def, CL_Option_getD_def, CL_Model_consN_def,
            oEL_THM, EL_APPEND_EQN]) >>
  rename1 `LENGTH ws = LENGTH ds` >>
  first_x_assum (qspecl_then
    [`ws`, `CL_Semantics_cons (CL_Semantics_interp L rho h') sigma`, `rho`] irule) >>
  simp [] >> rpt strip_tac >>
  qpat_x_assum `!n:num. _` (qspec_then `SUC n` mp_tac) >>
  `LENGTH ds - SUC n = LENGTH ds - 1 - n` by decide_tac >>
  `LENGTH ds - 1 - n < LENGTH ds` by decide_tac >>
  simp [CL_List_getD_def, oEL_def, CL_Option_getD_def, CL_Model_consN_def,
        oEL_THM, EL_APPEND_EQN, TAKE_compute]
QED

(* Lean: ConLeche.Model.spineFit_of_chain  Model_Inductives_StructRecKit.lean:500 *)
Theorem CL_Model_spineFit_of_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (ws:CL_Term_Term list) (rho:num -> 'V).
       LENGTH ws = LENGTH Ds ==>
       (!(n:num).
          n < LENGTH Ds ==>
          L.Mem (CL_Semantics_interp L rho (CL_List_getD ws n CL_Term_instInhabitedTerm))
            (CL_Semantics_interp L (CL_Model_chain L rho (TAKE n ws))
               (CL_List_getD (REVERSE Ds) (LENGTH Ds - 1 - n) CL_Term_instInhabitedTerm))) ==>
       CL_Semantics_SpineFit L rho Ds (MAP (CL_Semantics_interp L rho) ws))
Proof
rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> disch_tac >>
  drule_then (qspecl_then [`Ds`, `ws`, `rho`, `rho`] irule) CL_Model_spineFit_of_chain' >>
  fs [CL_Model_chain_def]
QED

(* Lean: ConLeche.Model.substFn_agree_of_comparand  Model_Inductives_StructRecKit.lean:510 *)
Theorem CL_Model_substFn_agree_of_comparand:
  !(phi:CL_Name -> num) (lps:CL_Name list) (lpsR:CL_Name list) (us:CL_Level list) (usj:CL_Level list).
    CL_Level_substFn phi lps usj =
      CL_Level_substFn phi lps (MAP (\(q:CL_Name). CL_Level_subst lpsR us (CL_Level_param q)) lps) ==>
    (!(q:CL_Name). MEM q lps ==> CL_Level_substFn phi lps usj q = CL_Level_substFn phi lpsR us q)
Proof
rpt gen_tac >> disch_tac >> asm_rewrite_tac [] >>
  `MAP (\q. CL_Level_subst lpsR us (CL_Level_param q)) lps =
    MAP (CL_Level_subst lpsR us) (MAP CL_Level_param lps)` by simp [MAP_MAP_o, combinTheory.o_DEF] >>
  asm_rewrite_tac [] >> simp [CL_Level_substFn_map_subst, CL_Level_substFn_map_param]
QED
