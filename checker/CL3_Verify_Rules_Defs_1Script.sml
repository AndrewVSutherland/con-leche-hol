Theory CL3_Verify_Rules_Defs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Rules_Rel CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Name CLT_Kernel_Level CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT_Kernel_PropWhen
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_CoreIO_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1
  CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.WhnfCoreBridge  Verify_Rules_Defs.lean:41 *)
Definition CL_Rules_WhnfCoreBridge_def:
  (CL_Rules_WhnfCoreBridge : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mu:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(c:bool) (d:num) (e:CL_Expr) (e':CL_Expr).
      CL_whnfCore mu eager env fuel d e c = CL_Except_ok e' ==> CL_Rules_Red env d e e'
End

(* Lean: ConLeche.Rules.WhnfBridge  Verify_Rules_Defs.lean:46 *)
Definition CL_Rules_WhnfBridge_def:
  (CL_Rules_WhnfBridge : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mu:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (e':CL_Expr).
      CL_whnf mu eager env fuel d e = CL_Except_ok e' ==> CL_Rules_Red env d e e'
End

(* Lean: ConLeche.Rules.DefEqBridge  Verify_Rules_Defs.lean:51 *)
Definition CL_Rules_DefEqBridge_def:
  (CL_Rules_DefEqBridge : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mu:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(d:num) (a:CL_Expr) (b:CL_Expr).
      CL_isDefEqCore mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b
End

(* Lean: ConLeche.Rules.InferBridge  Verify_Rules_Defs.lean:56 *)
Definition CL_Rules_InferBridge_def:
  (CL_Rules_InferBridge : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mu:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr).
      CL_inferTypeCore mu eager env fuel d e = CL_Except_ok t ==>
      CL_Rules_Infer env CL_Rules_Grade_full d e t
End

(* Lean: ConLeche.Rules.InferIOBridge  Verify_Rules_Defs.lean:61 *)
Definition CL_Rules_InferIOBridge_def:
  (CL_Rules_InferIOBridge : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mu:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr).
      CL_inferTypeCoreIO mu eager env fuel d e = CL_Except_ok t ==>
      CL_Rules_Infer env CL_Rules_Grade_io d e t
End

(* Lean: ConLeche.Rules.inferTypeIO_bridge  Verify_Rules_Defs.lean:67 *)
Theorem CL_Rules_inferTypeIO_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeIO mu eager env fuel d e = CL_Except_ok t ==> CL_Rules_Infer env CL_Rules_Grade_io d e t)
Proof
  simp [CL_Rules_InferIOBridge_def, CL_inferTypeIO_on]
QED

(* Lean: ConLeche.Rules.checkGuardRows_bridge  Verify_Rules_Defs.lean:75 *)
Theorem CL_Rules_checkGuardRows_bridge:
  !(env:CL_Env) (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (guardSort:CL_Level).
    (!(d:num) (e:CL_Expr) (t:CL_Expr).
       inf d e = CL_Except_ok t ==> CL_Rules_Infer env CL_Rules_Grade_io d e t) ==>
    (!(d:num) (e:CL_Expr) (t:CL_Expr). wh d e = CL_Except_ok t ==> CL_Rules_Red env d e t) ==>
    (!(rows:(num # CL_Expr) list).
       CL_checkGuardRows_CheckM inf wh guardSort rows = CL_Except_ok () ==>
       CL_Rules_GuardRows env guardSort rows)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> Induct
  >- simp [CL_Rules_GuardRows_nil] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp [CL_checkGuardRows_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> rename1 `wh _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs [] >>
  gvs [CL_Except_bind_simps, AllCaseEqs ()] >>
  metis_tac [CL_Rules_GuardRows_row]
QED

(* Lean: ConLeche.Rules.formerSortLoop_bridgeW  Verify_Rules_Defs.lean:105 *)
Theorem CL_Rules_formerSortLoop_bridgeW:
  !(env:CL_Env) (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
    (!(d:num) (e:CL_Expr) (t:CL_Expr). wh d e = CL_Except_ok t ==> CL_Rules_Red env d e t) ==>
    (!(n:num) (d:num) (e:CL_Expr) (s:CL_Level).
       CL_formerSortLoop_CheckM wh d n e = CL_Except_ok (SOME s) ==> CL_Rules_FormerSort env d n e s)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_formerSortLoop_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> rename1 `wh _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs []
  >- metis_tac [CL_Rules_FormerSort_sort] >>
  simp [ADD1] >> metis_tac [CL_Rules_FormerSort_pi]
QED

(* Lean: ConLeche.Rules.checkProjGuard_bridge  Verify_Rules_Defs.lean:131 *)
Theorem CL_Rules_checkProjGuard_bridge:
  !(env:CL_Env) (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
    (!(d:num) (e:CL_Expr) (t:CL_Expr).
       inf d e = CL_Except_ok t ==> CL_Rules_Infer env CL_Rules_Grade_io d e t) ==>
    (!(d:num) (e:CL_Expr) (t:CL_Expr). wh d e = CL_Except_ok t ==> CL_Rules_Red env d e t) ==>
    (!(entry:CL_ProjEntry) (us:CL_Level list).
       CL_checkProjGuard_CheckM inf wh env entry us = CL_Except_ok () ==> CL_Rules_ProjGuard env entry us)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  `!g rows. CL_checkGuardRows_CheckM inf wh g rows = CL_Except_ok () ==>
            CL_Rules_GuardRows env g rows` by
    (qspecl_then [`env`, `inf`, `wh`] mp_tac CL_Rules_checkGuardRows_bridge >> fs []) >>
  rpt gen_tac >>
  simp [CL_checkProjGuard_CheckM_def] >>
  Cases_on `CL_Env_findQ env (entry:CL_ProjEntry).structName` >> simp [] >>
  Cases_on `x` >> simp [CL_projGuardSort_CheckM_def] >>
  rename1 `CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cv caps)` >>
  Cases_on `CL_formerResSort (cv:CL_ConstantVal).type`
  >- (simp [CL_Except_bind_ok] >> rpt strip_tac >>
      rename1 `CL_formerSortLoop_CheckM wh 0 _ _ = CL_Except_ok o1` >>
      Cases_on `o1` >> gvs [] >>
      rename1 `CL_formerSortLoop_CheckM wh 0 _ _ = CL_Except_ok (SOME s)` >>
      `CL_Rules_FormerSort env 0 (caps.nIdx + caps.nparams)
          (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) s` by
        metis_tac [CL_Rules_formerSortLoop_bridgeW] >>
      Cases_on `CL_PropWhen_isNever (CL_Level_zeronessOf s)` >> gvs []
      >- metis_tac [SIMP_RULE bool_ss [Once ADD_COMM] CL_Rules_ProjGuard_never] >>
      Cases_on `CL_projGuardRows (CL_Env_findQ env) entry us` >> gvs [] >>
      metis_tac [SIMP_RULE bool_ss [Once ADD_COMM] CL_Rules_ProjGuard_mayVanish]) >>
  rename1 `CL_formerResSort cv.type = SOME s` >>
  Cases_on `CL_Level_isAlwaysZero s` >> simp [CL_Except_bind_simps]
  >- (Cases_on `CL_projGuardRows (CL_Env_findQ env) entry us` >> simp [] >>
      metis_tac [CL_Rules_ProjGuard_prop]) >>
  metis_tac [CL_Rules_ProjGuard_notProp]
QED

(* Lean: ConLeche.Rules.whnfCore_bridge_zero  Verify_Rules_Defs.lean:180 *)
Theorem CL_Rules_whnfCore_bridge_zero:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Rules_WhnfCoreBridge mu eager env 0
Proof
  simp [CL_Rules_WhnfCoreBridge_def, CL_whnfCore_zero]
QED

(* Lean: ConLeche.Rules.whnf_bridge_zero  Verify_Rules_Defs.lean:185 *)
Theorem CL_Rules_whnf_bridge_zero:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Rules_WhnfBridge mu eager env 0
Proof
  simp [CL_Rules_WhnfBridge_def, CL_whnf_zero]
QED

(* Lean: ConLeche.Rules.defeq_bridge_zero  Verify_Rules_Defs.lean:190 *)
Theorem CL_Rules_defeq_bridge_zero:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Rules_DefEqBridge mu eager env 0
Proof
  simp [CL_Rules_DefEqBridge_def, CL_isDefEqCore_zero]
QED

(* Lean: ConLeche.Rules.infer_bridge_zero  Verify_Rules_Defs.lean:195 *)
Theorem CL_Rules_infer_bridge_zero:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Rules_InferBridge mu eager env 0
Proof
  simp [CL_Rules_InferBridge_def, CL_inferTypeCore_zero]
QED

(* Lean: ConLeche.Rules.inferIO_bridge_zero  Verify_Rules_Defs.lean:200 *)
Theorem CL_Rules_inferIO_bridge_zero:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env). CL_Rules_InferIOBridge mu eager env 0
Proof
  simp [CL_Rules_InferIOBridge_def, CL_inferTypeCoreIO_zero]
QED
