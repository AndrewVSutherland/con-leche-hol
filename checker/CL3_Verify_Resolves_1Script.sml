Theory CL3_Verify_Resolves_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.Resolves  Verify_Resolves.lean:30 *)
Definition CL_Expr_Resolves_def:
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_bvar _) <=> T) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_sort _) <=> T) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_fvar _ _) <=> F) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_const n us) <=>
     (?(ci:CL_ConstantInfo).
        CL_Env_findQ env n = SOME ci /\ LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams)) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_app f a) <=>
     CL_Expr_Resolves env f /\ CL_Expr_Resolves env a) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_lam ty b) <=>
     CL_Expr_Resolves env ty /\ CL_Expr_Resolves env b) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_forallE ty b) <=>
     CL_Expr_Resolves env ty /\ CL_Expr_Resolves env b) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_letE _ v b) <=>
     CL_Expr_Resolves env v /\ CL_Expr_Resolves env b) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_proj TT i e) <=>
     IS_SOME (CL_Env_findProjQ env TT i) /\ CL_Expr_Resolves env e) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_lit (CL_Literal_natVal _)) <=>
     CL_natLitSupported env) /\
  ((CL_Expr_Resolves : CL_Env -> CL_Expr -> bool) (env:CL_Env) (CL_Expr_lit (CL_Literal_strVal _)) <=>
     CL_strLitSupported env)
End

(* Lean: ConLeche.Expr.resolves_liftLooseBVars  Verify_Resolves.lean:46 *)
Theorem CL_Expr_resolves_liftLooseBVars:
  !(env:CL_Env) (n:num) (e:CL_Expr) (c:num).
    CL_Expr_Resolves env (CL_Expr_liftLooseBVars n c e) <=> CL_Expr_Resolves env e
Proof
  rpt gen_tac >> qid_spec_tac `c` >> Induct_on `e` >>
  simp [CL_Expr_liftLooseBVars_def, CL_Expr_Resolves_def] >>
  rw [CL_Expr_Resolves_def]
QED

(* Lean: ConLeche.Expr.resolves_instantiateLift  Verify_Resolves.lean:54 *)
Theorem CL_Expr_resolves_instantiateLift:
  !(env:CL_Env) (vs:CL_Expr list).
    (!(v:CL_Expr). MEM v vs ==> CL_Expr_Resolves env v) ==>
    (!(e:CL_Expr) (d:num). CL_Expr_Resolves env e ==> CL_Expr_Resolves env (CL_Expr_instantiateLift e vs d))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLift_def, CL_Expr_Resolves_def] >>
  rw [CL_Expr_Resolves_def, CL_Expr_resolves_liftLooseBVars] >>
  first_x_assum irule >> simp [EL_MEM]
QED

(* Lean: ConLeche.Expr.resolves_instantiateLevelParams  Verify_Resolves.lean:82 *)
Theorem CL_Expr_resolves_instantiateLevelParams:
  !(env:CL_Env) (ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_Resolves env (CL_Expr_instantiateLevelParams ks us e) <=> CL_Expr_Resolves env e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_Resolves_def]
QED

(* Lean: ConLeche.Expr.resolves_mkAppN  Verify_Resolves.lean:89 *)
Theorem CL_Expr_resolves_mkAppN:
  !(env:CL_Env) (args:CL_Expr list) (f:CL_Expr).
    CL_Expr_Resolves env (CL_Expr_mkAppN f args) <=>
      CL_Expr_Resolves env f /\ (!(a:CL_Expr). MEM a args ==> CL_Expr_Resolves env a)
Proof
  gen_tac >> Induct_on `args` >>
  simp [CL_Expr_mkAppN_def, CL_Expr_Resolves_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.resolves_getApp  Verify_Resolves.lean:99 *)
Theorem CL_Expr_resolves_getApp:
  !(env:CL_Env) (e:CL_Expr).
    CL_Expr_Resolves env e ==>
    CL_Expr_Resolves env (CL_Expr_getAppFn e) /\
    (!(a:CL_Expr). MEM a (CL_Expr_getAppArgs e) ==> CL_Expr_Resolves env a)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def,
        CL_Expr_Resolves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Expr.resolves_stripPis  Verify_Resolves.lean:111 *)
Theorem CL_Expr_resolves_stripPis:
  !(env:CL_Env) (k:num) (e:CL_Expr) (ds:CL_Expr list) (b:CL_Expr).
    CL_Expr_stripPis k e = SOME (ds, b) ==>
    CL_Expr_Resolves env e ==>
    (!(x:CL_Expr). MEM x ds ==> CL_Expr_Resolves env x) /\ CL_Expr_Resolves env b
Proof
  gen_tac >> Induct_on `k`
  >- simp [CL_Expr_stripPis_def] >>
  Cases_on `e` >> simp [CL_Expr_stripPis_def, CL_Expr_Resolves_def] >>
  rpt strip_tac >> PairCases_on `x` >> gvs [] >> metis_tac []
QED
