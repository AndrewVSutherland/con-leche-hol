Theory CL_Semantics_Kit_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem kit_cons_shiftE[local]:
  !x n k rho.
    CL_Semantics_cons x (CL_Semantics_shiftE n k rho) =
    CL_Semantics_shiftE n (k + 1) (CL_Semantics_cons x rho)
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> qx_gen_tac `i` >> Cases_on `i` >>
  rw [CL_Semantics_shiftE_def, CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES]
QED

Theorem kit_cons_instE[local]:
  !x k y rho.
    CL_Semantics_cons x (CL_Semantics_instE k y rho) =
    CL_Semantics_instE (k + 1) y (CL_Semantics_cons x rho)
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> qx_gen_tac `i` >> Cases_on `i` >>
  rw [CL_Semantics_instE_def, CL_Semantics_cons_def, GSYM ADD1] >>
  Cases_on `n` >> fs [CL_Semantics_cons_def]
QED

Theorem kit_shiftE_succ_cons[local]:
  !x k rho. CL_Semantics_shiftE (k + 1) 0 (CL_Semantics_cons x rho) =
            CL_Semantics_shiftE k 0 rho
Proof
  simp [CL_Semantics_shiftE_def, CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES]
QED

Theorem kit_instE_zero[local]:
  !x rho. CL_Semantics_instE 0 x rho = CL_Semantics_cons x rho
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> qx_gen_tac `i` >> Cases_on `i` >>
  simp [CL_Semantics_instE_def, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.interp_liftN  Semantics_Kit.lean:30 *)
Theorem CL_Semantics_interp_liftN:
  !L n e k rho. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_liftN n e k) =
    CL_Semantics_interp L (CL_Semantics_shiftE n k rho) e
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_liftN_def, CL_Semantics_interp_def,
        GSYM kit_cons_shiftE] >>
  rw [CL_Semantics_shiftE_def]
QED

(* Lean: ConLeche.Semantics.interp_lift  Semantics_Kit.lean:67 *)
Theorem CL_Semantics_interp_lift:
  !L e rho. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_lift e) =
    CL_Semantics_interp L (\i. rho (i + 1)) e
Proof
  simp [CL_Term_Term_lift_def, CL_Semantics_interp_liftN,
        CL_Semantics_shiftE_def]
QED

(* Lean: ConLeche.Semantics.interp_lift_cons  Semantics_Kit.lean:71 *)
Theorem CL_Semantics_interp_lift_cons:
  !L e x rho. CL_SetTheory L ==>
    CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Term_Term_lift e) =
    CL_Semantics_interp L rho e
Proof
  simp [CL_Semantics_interp_lift, GSYM ADD1,
        CL_Semantics_cons_def, ETA_AX]
QED

(* Lean: ConLeche.Semantics.interp_inst  Semantics_Kit.lean:75 *)
Theorem CL_Semantics_interp_inst:
  !L e a k rho. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_inst e a k) =
    CL_Semantics_interp L
      (CL_Semantics_instE k (CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) a) rho) e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_inst_def, CL_Semantics_interp_def,
        kit_shiftE_succ_cons, GSYM kit_cons_instE] >>
  rw [CL_Semantics_instE_def, CL_Semantics_interp_def, CL_Semantics_interp_liftN]
QED

Theorem kit_cons_agree_below[local]:
  !k rho rho'. (!i. i < k ==> rho i = rho' i) ==>
    !x i. i < k + 1 ==> CL_Semantics_cons x rho i = CL_Semantics_cons x rho' i
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `i` >>
  simp [CL_Semantics_cons_def, GSYM ADD1]
QED

(* Lean: ConLeche.Semantics.interp_congr_below  Semantics_Kit.lean:131 *)
Theorem CL_Semantics_interp_congr_below:
  !L e k rho rho'. CL_SetTheory L ==>
    CL_Term_Term_bvarsBelow k e ==>
    (!i. i < k ==> rho i = rho' i) ==>
    CL_Semantics_interp L rho e = CL_Semantics_interp L rho' e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_interp_def] >>
  rpt strip_tac
  >~ [`CL_SetModel_lamV _ _ _ = _`] >-
    (MK_COMB_TAC >- (AP_TERM_TAC >> metis_tac []) >>
     simp [FUN_EQ_THM] >> metis_tac [kit_cons_agree_below])
  >~ [`CL_SetModel_piV _ _ _ = _`] >-
    (MK_COMB_TAC >- (AP_TERM_TAC >> metis_tac []) >>
     simp [FUN_EQ_THM] >> metis_tac [kit_cons_agree_below])
  >~ [`CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b = _`] >-
    (qmatch_goalsub_rename_tac
       `CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b =
        CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho' v) rho') b` >>
     `CL_Semantics_interp L rho v = CL_Semantics_interp L rho' v` by metis_tac [] >>
     asm_rewrite_tac [] >> metis_tac [kit_cons_agree_below])
  >> metis_tac []
QED

(* Lean: ConLeche.Semantics.interp_closed  Semantics_Kit.lean:180 *)
Theorem CL_Semantics_interp_closed:
  !L e. CL_SetTheory L ==>
    CL_Term_Term_bvarsBelow 0 e ==>
    !rho rho'. CL_Semantics_interp L rho e = CL_Semantics_interp L rho' e
Proof
  rpt strip_tac >>
  irule (Q.SPECL [`L`, `e`, `0`] CL_Semantics_interp_congr_below) >> simp []
QED

(* Lean: ConLeche.Semantics.interp_inst0  Semantics_Kit.lean:187 *)
Theorem CL_Semantics_interp_inst0:
  !L e a rho. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_inst e a 0) =
    CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) e
Proof
  simp [CL_Semantics_interp_inst, CL_Semantics_shiftE_def, ETA_AX,
        kit_instE_zero]
QED

(* Lean: ConLeche.Semantics.interp_mkAppN  Semantics_Kit.lean:192 *)
Theorem CL_Semantics_interp_mkAppN:
  !L rho ass f. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) =
    FOLDL (\r a. CL_SetTheory_app L r (CL_Semantics_interp L rho a))
      (CL_Semantics_interp L rho f) ass
Proof
  gen_tac >> gen_tac >> Induct_on `ass` >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def]
QED
