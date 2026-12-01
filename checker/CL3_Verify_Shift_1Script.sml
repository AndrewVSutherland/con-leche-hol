Theory CL3_Verify_Shift_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Verify_Shift CL_Verify_Shift_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Kernel_ExprOps_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarsBelow_iff  Verify_Shift.lean:38 *)
Theorem CL_Expr_fvarsBelow_iff:
  !(x:CL_Expr) (d:num). CL_Expr_fvarsBelow d x <=> CL_Expr_fvarRange x <= d
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_fvarRange_def, MAX_LE] >>
  TRY (rpt gen_tac >> decide_tac) >> metis_tac []
QED

(* Lean: ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero  Verify_Shift.lean:72 *)
Theorem CL_Expr_not_hasFvar_of_fvarsBelow_zero:
  !(e:CL_Expr). CL_Expr_fvarsBelow 0 e ==> ~CL_Expr_hasFvar e
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.to_wscopedB  Verify_Shift.lean:124 *)
Theorem CL_Expr_WScoped_to_wscopedB:
  !(e:CL_Expr) (d:num). CL_Expr_WScoped d e ==> CL_Expr_wscopedB d e
Proof
  Induct >> simp [CL_Expr_WScoped_def, CL_Expr_wscopedB_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.hasFvar_shiftFrom  Verify_Shift.lean:347 *)
Theorem CL_Expr_hasFvar_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_hasFvar (CL_Expr_shiftFrom p e) <=> CL_Expr_hasFvar e
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_hasFvar_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_hasFvar_def]
QED

(* Lean: ConLeche.Expr.shiftFrom_instantiate1_gen  Verify_Shift.lean:361 *)
Theorem CL_Expr_shiftFrom_instantiate1_gen:
  !(p:num) (v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_shiftFrom p (CL_Expr_instantiate1 e v k) =
      CL_Expr_instantiate1 (CL_Expr_shiftFrom p e) (CL_Expr_shiftFrom p v) k
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_instantiate1_def] >>
  rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_shiftFrom_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.shiftFrom_abstract1  Verify_Shift.lean:380 *)
Theorem CL_Expr_shiftFrom_abstract1:
  !(p:num) (d:num).
    p <= d ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_shiftFrom p (CL_Expr_abstract1 e d k) = CL_Expr_abstract1 (CL_Expr_shiftFrom p e) (d + 1) k)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_abstract1_def] >> rpt gen_tac >>
  rpt IF_CASES_TAC >> simp [CL_Expr_shiftFrom_def, CL_Expr_abstract1_def] >>
  rpt IF_CASES_TAC >> gvs [CL_Expr_shiftFrom_def, CL_Expr_abstract1_def] >> decide_tac
QED

(* Lean: ConLeche.Expr.WScoped.instantiateList  Verify_Shift.lean:398 *)
Theorem CL_Expr_WScoped_instantiateList:
  !(n:num) (vs:CL_Expr list).
    (!(v:CL_Expr). MEM v vs ==> CL_Expr_WScoped n v) ==>
    (!(e:CL_Expr) (d:num). CL_Expr_WScoped n e ==> CL_Expr_WScoped n (CL_Expr_instantiateList e vs d))
Proof
  gen_tac >> Induct >> simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.Expr.shiftFrom_instantiateList  Verify_Shift.lean:408 *)
Theorem CL_Expr_shiftFrom_instantiateList:
  !(p:num) (vs:CL_Expr list) (e:CL_Expr) (d:num).
    CL_Expr_shiftFrom p (CL_Expr_instantiateList e vs d) =
      CL_Expr_instantiateList (CL_Expr_shiftFrom p e) (MAP (CL_Expr_shiftFrom p) vs) d
Proof
  gen_tac >> Induct >> simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons,
                            CL_Expr_shiftFrom_instantiate1_gen]
QED

(* Lean: ConLeche.Expr.getAppFn_shiftFrom  Verify_Shift.lean:418 *)
Theorem CL_Expr_getAppFn_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_getAppFn (CL_Expr_shiftFrom p e) = CL_Expr_shiftFrom p (CL_Expr_getAppFn e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_getAppFn_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Expr.getAppArgs_shiftFrom  Verify_Shift.lean:425 *)
Theorem CL_Expr_getAppArgs_shiftFrom:
  !(p:num) (e:CL_Expr).
    CL_Expr_getAppArgs (CL_Expr_shiftFrom p e) = MAP (CL_Expr_shiftFrom p) (CL_Expr_getAppArgs e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_getAppArgs_def, MAP_APPEND] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_getAppArgs_def]
QED

(* Lean: ConLeche.Expr.shiftFrom_mkAppN  Verify_Shift.lean:432 *)
Theorem CL_Expr_shiftFrom_mkAppN:
  !(p:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_shiftFrom p (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_shiftFrom p f) (MAP (CL_Expr_shiftFrom p) ass)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.Expr.wscopedB_shiftFrom  Verify_Shift.lean:442 *)
Theorem CL_Expr_wscopedB_shiftFrom:
  !(p:num) (e:CL_Expr) (d:num).
    p <= d ==> (CL_Expr_wscopedB (d + 1) (CL_Expr_shiftFrom p e) <=> CL_Expr_wscopedB d e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_wscopedB_def] >>
  rpt strip_tac >> TRY (IF_CASES_TAC >> simp [CL_Expr_wscopedB_def]) >>
  metis_tac [DECIDE ``!p d i:num. p <= d /\ ~(p <= i) ==> i < d + 1 /\ i < d``]
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_shiftFrom  Verify_Shift.lean:461 *)
Theorem CL_Expr_looseBVarsBounded_shiftFrom:
  !(p:num) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k (CL_Expr_shiftFrom p e) <=> CL_Expr_looseBVarsBounded k e
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_looseBVarsBounded_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Expr.unshiftFrom  Verify_Shift.lean:469 *)
Definition CL_Expr_unshiftFrom_def:
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_bvar i) = CL_Expr_bvar i /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_fvar idx ty) =
    (if idx > p then CL_Expr_fvar (idx - 1) (CL_Expr_unshiftFrom p ty) else CL_Expr_fvar idx ty) /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_sort u) = CL_Expr_sort u /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_const n us) = CL_Expr_const n us /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_unshiftFrom p f) (CL_Expr_unshiftFrom p a) /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_unshiftFrom p ty) (CL_Expr_unshiftFrom p body) /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_unshiftFrom p ty) (CL_Expr_unshiftFrom p body) /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_letE ty vall body) =
    CL_Expr_letE (CL_Expr_unshiftFrom p ty) (CL_Expr_unshiftFrom p vall) (CL_Expr_unshiftFrom p body) /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_lit l) = CL_Expr_lit l /\
  (CL_Expr_unshiftFrom : num -> CL_Expr -> CL_Expr) (p:num) (CL_Expr_proj s i e) =
    CL_Expr_proj s i (CL_Expr_unshiftFrom p e)
End

(* Lean: ConLeche.Expr.unshiftFrom_shiftFrom  Verify_Shift.lean:485 *)
Theorem CL_Expr_unshiftFrom_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_unshiftFrom p (CL_Expr_shiftFrom p e) = e
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_unshiftFrom_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_unshiftFrom_def] >>
  rw [] >> gvs [] >> decide_tac
QED
