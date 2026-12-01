Theory CL3_Verify_Inductives_TargetAuxFire_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Shift CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Env CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2 CL3_Verify_Inductives_TargetAuxFire_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.abstractRange_hasFvar  Verify_Inductives_TargetAuxFire.lean:409 *)
Theorem CL_abstractRange_hasFvar:
  !(rP:num) (e:CL_Expr) (c:num).
    CL_Expr_fvarsBelow rP e ==> ~CL_Expr_hasFvar (CL_Expr_abstractRange e 0 rP c)
Proof
  gen_tac >> Induct_on `e` >>
  rw [CL_Expr_fvarsBelow_def, CL_Expr_abstractRange_def, CL_Expr_hasFvar_def] >>
  simp [CL_Expr_hasFvar_def]
QED

(* Lean: ConLeche.abstractRange_bounded  Verify_Inductives_TargetAuxFire.lean:423 *)
Theorem CL_abstractRange_bounded:
  !(rP:num) (e:CL_Expr) (c:num).
    CL_Expr_fvarsBelow rP e ==>
    CL_Expr_looseBVarsBounded c e ==>
    CL_Expr_looseBVarsBounded (c + rP) (CL_Expr_abstractRange e 0 rP c)
Proof
  gen_tac >> Induct_on `e` >>
  rw [CL_Expr_fvarsBelow_def, CL_Expr_abstractRange_def, CL_Expr_looseBVarsBounded_def] >>
  fs [CL_Expr_looseBVarsBounded_def] >>
  TRY (intLib.ARITH_TAC) >>
  PURE_ONCE_REWRITE_TAC [DECIDE ``!(x:num) y. x + (y + 1) = (x + 1) + y``] >>
  simp []
QED

(* Lean: ConLeche.stripPis_pred  Verify_Inductives_TargetAuxFire.lean:445 *)
Theorem CL_stripPis_pred:
  !(P:CL_Expr -> bool).
    (!(t:CL_Expr) (b:CL_Expr). P (CL_Expr_forallE t b) ==> P b) ==>
    (!(n:num) (e:CL_Expr) (pre:CL_Expr list) (r:CL_Expr).
       CL_Expr_stripPis n e = SOME (pre, r) ==> P e ==> P r)
Proof
  gen_tac >> strip_tac >> Induct_on `n`
  >- simp [CL_Expr_stripPis_def] >>
  Cases_on `e` >> simp [CL_Expr_stripPis_def] >>
  rw [OPTION_MAP_EQ_SOME] >> pairarg_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.mkAppN_pred  Verify_Inductives_TargetAuxFire.lean:463 *)
Theorem CL_mkAppN_pred:
  !(P:CL_Expr -> bool).
    (!(f:CL_Expr) (a:CL_Expr). P (CL_Expr_app f a) ==> P f /\ P a) ==>
    (!(args:CL_Expr list) (f:CL_Expr).
       P (CL_Expr_mkAppN f args) ==> P f /\ (!(a:CL_Expr). MEM a args ==> P a))
Proof
  gen_tac >> strip_tac >> Induct_on `args` >>
  simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  res_tac >> metis_tac []
QED

(* Lean: ConLeche.allLevelParamsDefined_liftLooseBVars  Verify_Inductives_TargetAuxFire.lean:478 *)
Theorem CL_allLevelParamsDefined_liftLooseBVars:
  !(lps:CL_Name list) (k:num) (e:CL_Expr) (c:num).
    CL_Expr_allLevelParamsDefined lps (CL_Expr_liftLooseBVars k c e) <=> CL_Expr_allLevelParamsDefined lps e
Proof
  rpt gen_tac >> qid_spec_tac `c` >> Induct_on `e` >>
  simp [CL_Expr_liftLooseBVars_def, CL_Expr_allLevelParamsDefined_def] >>
  rw [CL_Expr_allLevelParamsDefined_def]
QED

(* Lean: ConLeche.constsResolve_liftLooseBVars  Verify_Inductives_TargetAuxFire.lean:485 *)
Theorem CL_constsResolve_liftLooseBVars:
  !(env:CL_Env) (k:num) (e:CL_Expr) (c:num).
    CL_Expr_constsResolve env (CL_Expr_liftLooseBVars k c e) <=> CL_Expr_constsResolve env e
Proof
  rpt gen_tac >> qid_spec_tac `c` >> Induct_on `e` >>
  simp [CL_Expr_liftLooseBVars_def, CL_Expr_constsResolve_def] >>
  rw [CL_Expr_constsResolve_def]
QED

(* Lean: ConLeche.ClassOutParams  Verify_Inductives_TargetAuxFire.lean:491 *)
Definition CL_ClassOutParams_def:
  (CL_ClassOutParams : num -> CL_TargetMajor -> bool) (nP:num) (M:CL_TargetMajor) <=>
    M.member = NONE ==>
    LENGTH M.ds = M.nPc /\ (!(x:CL_Expr). MEM x M.ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP)
End

Theorem target_aux_mapM_opt_length[local]:
  !f xs ys. CL_List_mapM_opt f xs = SOME ys ==> LENGTH ys = LENGTH xs
Proof
  gen_tac >> Induct_on `xs` >>
  rw [CL_List_mapM_opt_def, AllCaseEqs()] >> gvs []
QED

(* Lean: ConLeche.ClassGen.prefixBinders_length  Verify_Inductives_TargetAuxFire.lean:497 *)
Theorem CL_ClassGen_prefixBinders_length:
  !(g:CL_ClassGen) (pre:CL_Expr list).
    CL_ClassGen_prefixBinders g = SOME pre ==> LENGTH pre = LENGTH g.params + LENGTH g.slots
Proof
  rw [CL_ClassGen_prefixBinders_def, AllCaseEqs()] >>
  gvs [] >>
  drule target_aux_mapM_opt_length >> simp [LENGTH_COUNT_LIST]
QED
