Theory CL3_Verify_InferIOLemmas_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_CoreIO_1
  CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeCoreIO_forall_inv  Verify_InferIOLemmas.lean:31 *)
Theorem CL_inferTypeCoreIO_forall_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_forallE ty body) = CL_Except_ok t ==>
    (?(tty:CL_Expr) (u:CL_Level) (bt:CL_Expr) (v:CL_Level).
       CL_inferTypeCoreIO mode eager env fuel d ty = CL_Except_ok tty /\
       CL_whnf mode eager env fuel d tty = CL_Except_ok (CL_Expr_sort u) /\
       CL_inferTypeCoreIO mode eager env fuel (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) =
         CL_Except_ok bt /\
       CL_ensureSortCore mode eager env fuel (d + 1) bt = CL_Except_ok v /\
       t = CL_Expr_sort (CL_Level_imax u v))
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def,
        CL_inferIO_def, CL_pureFnsIO_whnf, CL_ensureSortIO_def,
        CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs [CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCoreIO_lam_inv  Verify_InferIOLemmas.lean:81 *)
Theorem CL_inferTypeCoreIO_lam_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_lam ty body) = CL_Except_ok t ==>
    (?(bt:CL_Expr).
       CL_inferTypeCoreIO mode eager env fuel (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) =
         CL_Except_ok bt /\
       t = CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0))
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def,
        CL_inferIO_def, CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCoreIO_app_inv  Verify_InferIOLemmas.lean:103 *)
Theorem CL_inferTypeCoreIO_app_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (f:CL_Expr) (a:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_app f a) = CL_Except_ok t ==>
    (?(tf:CL_Expr) (ty':CL_Expr) (body':CL_Expr).
       CL_inferTypeCoreIO mode eager env fuel d f = CL_Except_ok tf /\
       CL_whnf mode eager env fuel d tf = CL_Except_ok (CL_Expr_forallE ty' body') /\
       t = CL_Expr_instantiate1 body' a 0)
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def,
        CL_inferIO_def, CL_pureFnsIO_whnf, CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCoreIO_letE_inv  Verify_InferIOLemmas.lean:140 *)
Theorem CL_inferTypeCoreIO_letE_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (v:CL_Expr) (b:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_letE ty v b) = CL_Except_ok t ==>
    CL_inferTypeCoreIO mode eager env fuel d (CL_Expr_instantiate1 b v 0) = CL_Except_ok t
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def, CL_inferIO_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_proj_inv  Verify_InferIOLemmas.lean:151 *)
Theorem CL_inferTypeCoreIO_proj_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_proj sn i e) = CL_Except_ok t ==>
    (?(tpe:CL_Expr) (te:CL_Expr) (TT:CL_Name) (us:CL_Level list) (entry:CL_ProjEntry).
       CL_inferTypeCoreIO mode eager env fuel d e = CL_Except_ok tpe /\
       CL_whnf mode eager env fuel d tpe = CL_Except_ok te /\
       CL_Expr_getAppFn te = CL_Expr_const TT us /\
       CL_Env_findProjQ env TT i = SOME entry /\
       LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
       LENGTH us = LENGTH entry.levelParams /\
       CL_checkProjGuard_CheckM (CL_pureFnsIO mode eager env fuel).infer
         (CL_pureFnsIO mode eager env fuel).whnf
         env
         entry
         us =
         CL_Except_ok () /\
       t = CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) e /\
       TT = sn)
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def,
        CL_inferIO_def, CL_pureFnsIO_whnf, CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok te` >>
  Cases_on `CL_Expr_getAppFn te` >> gvs [] >>
  rename1 `CL_Expr_getAppFn te = CL_Expr_const head us` >>
  Cases_on `CL_Env_findProjQ env head i` >> gvs [] >>
  qpat_x_assum `(if _ then _ else _) = CL_Except_ok _` mp_tac >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac [oneTheory.one]
QED

(* Lean: ConLeche.inferTypeCoreIO_lit_eq  Verify_InferIOLemmas.lean:219 *)
Theorem CL_inferTypeCoreIO_lit_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (l:CL_Literal).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_lit l) =
      CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_lit l)
Proof
  rpt gen_tac >> Cases_on `l` >>
  simp [CL_inferTypeCoreIO_succ, CL_inferTypeCore_succ,
        CL_inferBodyIO_CheckM_def, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_sort_eq  Verify_InferIOLemmas.lean:241 *)
Theorem CL_inferTypeCoreIO_sort_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (u:CL_Level).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_sort u) =
      CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_sort u)
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferTypeCore_succ,
        CL_inferBodyIO_CheckM_def, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_fvar_eq  Verify_InferIOLemmas.lean:248 *)
Theorem CL_inferTypeCoreIO_fvar_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (idx:num) (ty:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_fvar idx ty) =
      CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_fvar idx ty)
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferTypeCore_succ,
        CL_inferBodyIO_CheckM_def, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_const_eq  Verify_InferIOLemmas.lean:256 *)
Theorem CL_inferTypeCoreIO_const_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (n:CL_Name) (us:CL_Level list).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_const n us) =
      CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_const n us)
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferTypeCore_succ,
        CL_inferBodyIO_CheckM_def, CL_inferBody_CheckM_def]
QED
