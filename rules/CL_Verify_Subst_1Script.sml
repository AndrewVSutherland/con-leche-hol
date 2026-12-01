Theory CL_Verify_Subst_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_ExprOps_1
  CL_Verify_Shift_1 CL_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiate1_instantiate1  Verify_Subst.lean:20 *)
Theorem CL_Expr_instantiate1_instantiate1:
  !a b. CL_Expr_looseBVarsBounded 0 a ==> CL_Expr_looseBVarsBounded 0 b ==>
    !e j k. j <= k ==>
      CL_Expr_instantiate1 (CL_Expr_instantiate1 e a (k + 1)) b j =
      CL_Expr_instantiate1 (CL_Expr_instantiate1 e b j) a k
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!v k. CL_Expr_instantiate1 a v k = a /\ CL_Expr_instantiate1 b v k = b`
    by metis_tac[CL_Expr_instantiate1_eq_self, CL_Expr_looseBVarsBounded_mono,
                 arithmeticTheory.ZERO_LESS_EQ] >>
  Induct >> simp[CL_Expr_instantiate1_def] >> rw[] >>
  TRY (first_x_assum irule >> decide_tac) >>
  rpt (IF_CASES_TAC >> fs[CL_Expr_instantiate1_def] >> TRY decide_tac) >>
  fs[CL_Expr_instantiate1_def] >>
  PURE_REWRITE_TAC [numLib.DECIDE ``!k:num. k + 2 = (k + 1) + 1``] >>
  first_x_assum irule >> decide_tac
QED

(* Lean: ConLeche.Expr.stripPis_instantiate1_isSome  Verify_Subst.lean:64 *)
Theorem CL_Expr_stripPis_instantiate1_isSome:
  !v k e j. IS_SOME (CL_Expr_stripPis k e) ==>
    IS_SOME (CL_Expr_stripPis k (CL_Expr_instantiate1 e v j))
Proof
  gen_tac >> Induct >> simp[CL_Expr_stripPis_def] >>
  Cases >> simp[CL_Expr_stripPis_def, CL_Expr_instantiate1_def,
                optionTheory.IS_SOME_MAP]
QED

(* Lean: ConLeche.Expr.ErasedEq  Verify_Subst.lean:78 *)
Definition CL_Expr_ErasedEq_def:
  (CL_Expr_ErasedEq (CL_Expr_bvar i) (CL_Expr_bvar j) <=> i = j) /\
  (CL_Expr_ErasedEq (CL_Expr_fvar i _) (CL_Expr_fvar j _) <=> i = j) /\
  (CL_Expr_ErasedEq (CL_Expr_sort u) (CL_Expr_sort v) <=> u = v) /\
  (CL_Expr_ErasedEq (CL_Expr_const n us) (CL_Expr_const n' us') <=>
    n = n' /\ us = us') /\
  (CL_Expr_ErasedEq (CL_Expr_app f a) (CL_Expr_app g b) <=>
    CL_Expr_ErasedEq f g /\ CL_Expr_ErasedEq a b) /\
  (CL_Expr_ErasedEq (CL_Expr_lam ty b) (CL_Expr_lam ty' b') <=>
    CL_Expr_ErasedEq ty ty' /\ CL_Expr_ErasedEq b b') /\
  (CL_Expr_ErasedEq (CL_Expr_forallE ty b) (CL_Expr_forallE ty' b') <=>
    CL_Expr_ErasedEq ty ty' /\ CL_Expr_ErasedEq b b') /\
  (CL_Expr_ErasedEq (CL_Expr_letE ty v b) (CL_Expr_letE ty' v' b') <=>
    CL_Expr_ErasedEq ty ty' /\ CL_Expr_ErasedEq v v' /\ CL_Expr_ErasedEq b b') /\
  (CL_Expr_ErasedEq (CL_Expr_lit l) (CL_Expr_lit l') <=> l = l') /\
  (CL_Expr_ErasedEq (CL_Expr_proj s i e) (CL_Expr_proj s' i' e') <=>
    s = s' /\ i = i' /\ CL_Expr_ErasedEq e e') /\
  (CL_Expr_ErasedEq _ _ <=> F)
End

(* Lean: ConLeche.Expr.ErasedEq.rfl  Verify_Subst.lean:96 *)
Theorem CL_Expr_ErasedEq_rfl:
  !e. CL_Expr_ErasedEq e e
Proof
  Induct >> simp[CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Expr.ErasedEq.instantiate1  Verify_Subst.lean:100 *)
Theorem CL_Expr_ErasedEq_instantiate1:
  !e e' v v' k. CL_Expr_ErasedEq e e' ==> CL_Expr_ErasedEq v v' ==>
    CL_Expr_ErasedEq (CL_Expr_instantiate1 e v k) (CL_Expr_instantiate1 e' v' k)
Proof
  Induct >> rpt gen_tac >>
  rename1 `CL_Expr_ErasedEq (CL_Expr_instantiate1 _ _ _) (CL_Expr_instantiate1 rhs _ _)` >>
  Cases_on `rhs` >> simp[CL_Expr_ErasedEq_def, CL_Expr_instantiate1_def] >>
  rw[] >> fs[CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Expr.stripPis_instantiate1_eq  Verify_Subst.lean:230 *)
Theorem CL_Expr_stripPis_instantiate1_eq:
  !v k e bs bs' body body' j.
    CL_Expr_stripPis k e = SOME (bs, body) ==>
    CL_Expr_stripPis k (CL_Expr_instantiate1 e v j) = SOME (bs', body') ==>
    body' = CL_Expr_instantiate1 body v (j + k) /\
    !i b b'. oEL i bs = SOME b ==> oEL i bs' = SOME b' ==>
      b' = CL_Expr_instantiate1 b v (j + i)
Proof
  gen_tac >> Induct
  >- (rw[CL_Expr_stripPis_def] >> gvs[listTheory.oEL_def]) >>
  Cases >> simp[CL_Expr_stripPis_def, CL_Expr_instantiate1_def,
                optionTheory.OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >> conj_tac
  >- fs[GSYM arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES] >>
  Cases >> simp[listTheory.oEL_def] >> rpt strip_tac >>
  res_tac >> fs[GSYM arithmeticTheory.ADD1, arithmeticTheory.ADD_CLAUSES]
QED

(* Lean: ConLeche.Expr.instSeq  Verify_Subst.lean:425 *)
Definition CL_Expr_instSeq_def:
  CL_Expr_instSeq [] t e = e /\
  CL_Expr_instSeq (a :: ass) t e =
    CL_Expr_instSeq ass (t - 1) (CL_Expr_instantiate1 e a t)
End

(* Lean: ConLeche.Expr.fvarsBelow_instantiate1_gen  Verify_Subst.lean:1084 *)
Theorem CL_Expr_fvarsBelow_instantiate1_gen:
  !d a. CL_Expr_fvarsBelow d a ==>
    !e k. CL_Expr_fvarsBelow d e ==> CL_Expr_fvarsBelow d (CL_Expr_instantiate1 e a k)
Proof
  rpt gen_tac >> disch_tac >>
  Induct >> simp[CL_Expr_instantiate1_def, CL_Expr_fvarsBelow_def] >>
  rw[] >> simp[CL_Expr_fvarsBelow_def]
QED

(* Lean: ConLeche.Expr.substFvarAt  Verify_Subst.lean:1094 *)
Definition CL_Expr_substFvarAt_def:
  CL_Expr_substFvarAt p a (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_Expr_substFvarAt p a (CL_Expr_fvar idx ty) =
    (if idx = p then a
     else if idx > p then CL_Expr_fvar (idx - 1) (CL_Expr_substFvarAt p a ty)
     else CL_Expr_fvar idx ty) /\
  CL_Expr_substFvarAt p a (CL_Expr_sort u) = CL_Expr_sort u /\
  CL_Expr_substFvarAt p a (CL_Expr_const n us) = CL_Expr_const n us /\
  CL_Expr_substFvarAt p a (CL_Expr_app f b) =
    CL_Expr_app (CL_Expr_substFvarAt p a f) (CL_Expr_substFvarAt p a b) /\
  CL_Expr_substFvarAt p a (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_substFvarAt p a ty) (CL_Expr_substFvarAt p a body) /\
  CL_Expr_substFvarAt p a (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_substFvarAt p a ty) (CL_Expr_substFvarAt p a body) /\
  CL_Expr_substFvarAt p a (CL_Expr_letE ty vall body) =
    CL_Expr_letE (CL_Expr_substFvarAt p a ty) (CL_Expr_substFvarAt p a vall)
      (CL_Expr_substFvarAt p a body) /\
  CL_Expr_substFvarAt p a (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_Expr_substFvarAt p a (CL_Expr_proj s i e) = CL_Expr_proj s i (CL_Expr_substFvarAt p a e)
End

(* Lean: ConLeche.Expr.substFvarAt_instantiate1  Verify_Subst.lean:1111 *)
Theorem CL_Expr_substFvarAt_instantiate1:
  !p d. p <= d ==>
    !ty a. CL_Expr_looseBVarsBounded 0 a ==>
    !e k. CL_Expr_substFvarAt p a (CL_Expr_instantiate1 e (CL_Expr_fvar (d + 1) ty) k) =
    CL_Expr_instantiate1 (CL_Expr_substFvarAt p a e)
      (CL_Expr_fvar d (CL_Expr_substFvarAt p a ty)) k
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `!v k. CL_Expr_instantiate1 a v k = a`
    by metis_tac[CL_Expr_instantiate1_eq_self, CL_Expr_looseBVarsBounded_mono,
                 arithmeticTheory.ZERO_LESS_EQ] >>
  `d + 1 <> p /\ d + 1 > p` by decide_tac >>
  Induct >> simp[CL_Expr_instantiate1_def, CL_Expr_substFvarAt_def] >>
  rw[] >> fs[CL_Expr_instantiate1_def, CL_Expr_substFvarAt_def]
QED
