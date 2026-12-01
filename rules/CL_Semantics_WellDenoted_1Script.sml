Theory CL_Semantics_WellDenoted_1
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
  CL_Semantics_Interp_1 CL_Semantics_Kit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted_bvar  Semantics_WellDenoted.lean:76 *)
Theorem CL_Semantics_WellDenoted_bvar:
  !L rho i. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_bvar i) <=> T)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_sort  Semantics_WellDenoted.lean:78 *)
Theorem CL_Semantics_WellDenoted_sort:
  !L rho u. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_sort u) <=> T)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_const  Semantics_WellDenoted.lean:80 *)
Theorem CL_Semantics_WellDenoted_const:
  !L rho c us. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_const c us) <=> T)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_prf  Semantics_WellDenoted.lean:83 *)
Theorem CL_Semantics_WellDenoted_prf:
  !L rho. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho CL_Term_Term_prf <=> T)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_pi  Semantics_WellDenoted.lean:85 *)
Theorem CL_Semantics_WellDenoted_pi:
  !L rho A B. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) <=>
     CL_Semantics_WellDenoted L rho A /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) /\
     (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
          CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B) /\
     (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)))
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_lam  Semantics_WellDenoted.lean:91 *)
Theorem CL_Semantics_WellDenoted_lam:
  !L rho A b. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) <=>
     CL_Semantics_WellDenoted L rho A /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) /\
     (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
          CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) b))
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_app  Semantics_WellDenoted.lean:96 *)
Theorem CL_Semantics_WellDenoted_app:
  !L rho f a. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) <=>
     CL_Semantics_WellDenoted L rho f /\
     CL_Semantics_WellDenoted L rho a /\
     CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a))
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_fst  Semantics_WellDenoted.lean:101 *)
Theorem CL_Semantics_WellDenoted_fst:
  !L rho e. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_fst e) <=>
     CL_Semantics_WellDenoted L rho e /\
     (?u v A Bf.
        L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_sigmaSet L (MAX u v) A Bf) /\
        L.Mem A (CL_SetTheory_univ L u) /\
        (!x. L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v))))
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_snd  Semantics_WellDenoted.lean:107 *)
Theorem CL_Semantics_WellDenoted_snd:
  !L rho e. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e) <=>
     CL_Semantics_WellDenoted L rho e /\
     (?u v A Bf.
        L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_sigmaSet L (MAX u v) A Bf) /\
        L.Mem A (CL_SetTheory_univ L u) /\
        (!x. L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v))))
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_eqE  Semantics_WellDenoted.lean:113 *)
Theorem CL_Semantics_WellDenoted_eqE:
  !L rho a b. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_eqE a b) <=>
     CL_Semantics_WellDenoted L rho a /\ CL_Semantics_WellDenoted L rho b)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_letE  Semantics_WellDenoted.lean:116 *)
Theorem CL_Semantics_WellDenoted_letE:
  !L rho v b. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_letE v b) <=>
     CL_Semantics_WellDenoted L rho v /\
     CL_Semantics_WellDenoted L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b)
Proof
  simp [CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_liftN  Semantics_WellDenoted.lean:125 *)
Theorem CL_Semantics_WellDenoted_liftN:
  !L n e k rho. CL_SetTheory L ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_liftN n e k) <=>
     CL_Semantics_WellDenoted L (CL_Semantics_shiftE n k rho) e)
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_liftN_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_liftN, GSYM CL_Semantics_cons_shiftE]
QED

(* Lean: ConLeche.Semantics.WellDenoted_inst  Semantics_WellDenoted.lean:172 *)
Theorem CL_Semantics_WellDenoted_inst:
  !L e a k rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L (CL_Semantics_shiftE k 0 rho) a ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_inst e a k) <=>
     CL_Semantics_WellDenoted L
       (CL_Semantics_instE k (CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) a) rho) e)
Proof
  gen_tac >> Induct_on `e` >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  simp [CL_Term_Term_inst_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_inst, CL_Semantics_shiftE_succ_cons,
        GSYM CL_Semantics_cons_instE] >>
  IF_CASES_TAC >> simp [CL_Semantics_WellDenoted_def] >>
  IF_CASES_TAC >> simp [CL_Semantics_WellDenoted_def, CL_Semantics_WellDenoted_liftN]
QED

(* Lean: ConLeche.Semantics.WellDenoted_inst0  Semantics_WellDenoted.lean:240 *)
Theorem CL_Semantics_WellDenoted_inst0:
  !L e a rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho a ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_inst e a 0) <=>
     CL_Semantics_WellDenoted L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) e)
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  mp_tac (Q.SPECL [`L`, `e`, `a`, `0`, `rho`] CL_Semantics_WellDenoted_inst) >>
  simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero]
QED
