Theory CL3_Verify_Rules_DefEqStepInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Kernel_Expr_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.QuickExit  Verify_Rules_DefEqStepInv.lean:38 *)
Inductive CL_Rules_QuickExit:
[CL_Rules_QuickExit_refl:]
  (!(a:CL_Expr). CL_Rules_QuickExit mu eager env fuel d a a)
[CL_Rules_QuickExit_sort:]
  (!(u:CL_Level) (v:CL_Level).
     CL_Level_isEquiv u v = SOME T ==>
     CL_Rules_QuickExit mu eager env fuel d (CL_Expr_sort u) (CL_Expr_sort v))
[CL_Rules_QuickExit_lit:]
  (!(l:CL_Literal). CL_Rules_QuickExit mu eager env fuel d (CL_Expr_lit l) (CL_Expr_lit l))
[CL_Rules_QuickExit_forallE:]
  (!(ty1:CL_Expr) (bd1:CL_Expr) (ty2:CL_Expr) (bd2:CL_Expr).
     CL_defeqBindersFueled mu eager env fuel F CL_bindersFuel d [] ty1 bd1 ty2 bd2 = CL_Except_ok T ==>
     CL_Rules_QuickExit mu eager env fuel d (CL_Expr_forallE ty1 bd1) (CL_Expr_forallE ty2 bd2))
[CL_Rules_QuickExit_lam:]
  (!(ty1:CL_Expr) (bd1:CL_Expr) (ty2:CL_Expr) (bd2:CL_Expr).
     CL_defeqBindersFueled mu eager env fuel T CL_bindersFuel d [] ty1 bd1 ty2 bd2 = CL_Except_ok T ==>
     CL_Rules_QuickExit mu eager env fuel d (CL_Expr_lam ty1 bd1) (CL_Expr_lam ty2 bd2))
End

(* Lean: ConLeche.Rules.defeqDomain_inv  Verify_Rules_DefEqStepInv.lean:58 *)
Theorem CL_Rules_defeqDomain_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr).
    CL_defeqDomain_CheckM (CL_pureFns mu eager env fuel) d fvs ty1 ty2 dom2 = CL_Except_ok T ==>
    ty1 = ty2 \/
    CL_isDefEqCore mu eager env fuel d (CL_Expr_instantiateList ty1 fvs 0) dom2 = CL_Except_ok T
Proof
  rw [CL_defeqDomain_CheckM_def, CL_isDefEqCore_def] >> gvs []
QED

(* Lean: ConLeche.Rules.defeqBindersInner_inv  Verify_Rules_DefEqStepInv.lean:68 *)
Theorem CL_Rules_defeqBindersInner_inv:
  !(eager:bool) (env:CL_Env) (fuel:num) (lam:bool) (d:num) (b1:CL_Expr) (b2:CL_Expr).
    CL_defeqBindersInnerFueled CL_CheckMode_verified eager env fuel lam d b1 b2 = CL_Except_ok T ==>
    CL_isDefEqCore CL_CheckMode_verified eager env fuel (d + 1) b1 b2 = CL_Except_ok T /\
    (lam ==>
     (?(t1:CL_Expr) (t2:CL_Expr).
        CL_inferTypeCore CL_CheckMode_verified eager env fuel (d + 1) b1 = CL_Except_ok t1 /\
        CL_inferTypeCore CL_CheckMode_verified eager env fuel (d + 1) b2 = CL_Except_ok t2 /\
        CL_isDefEqCore CL_CheckMode_verified eager env fuel (d + 1) t1 t2 = CL_Except_ok T))
Proof
  rpt gen_tac >> Cases_on `lam` >>
  simp [CL_defeqBindersInnerFueled_def, CL_defeqBindersInner_CheckM_def,
        CL_CheckMode_verifiedChecks_def, CL_Except_bind_ok, CL_inferTypeCore_def,
        CL_isDefEqCore_def] >>
  strip_tac >> Cases_on `r1` >> gvs [CL_Except_bind_ok] >>
  Cases_on `r4` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Rules.defeqBinders_inv  Verify_Rules_DefEqStepInv.lean:100 *)
Theorem CL_Rules_defeqBinders_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (lam:bool) (k:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (bd1:CL_Expr) (ty2:CL_Expr) (bd2:CL_Expr).
    CL_defeqBindersFueled mu eager env fuel lam k d fvs ty1 bd1 ty2 bd2 = CL_Except_ok T ==>
    CL_defeqDomain_CheckM (CL_pureFns mu eager env fuel) d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0) =
      CL_Except_ok T /\
    ((?(k':num) (ty1':CL_Expr) (bd1':CL_Expr) (ty2':CL_Expr) (bd2':CL_Expr).
        k = k' + 1 /\
        CL_Expr_binderPairQ lam bd1 bd2 = SOME (ty1', (bd1', (ty2', bd2'))) /\
        CL_defeqBindersFueled mu eager env fuel lam k' (d + 1)
          (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
          ty1'
          bd1'
          ty2'
          bd2' =
          CL_Except_ok T) \/
     CL_defeqBindersInnerFueled mu eager env fuel lam d
       (CL_Expr_instantiateList bd1 (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs) 0)
       (CL_Expr_instantiateList bd2 (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs) 0) =
       CL_Except_ok T)
Proof
  rpt gen_tac >> Cases_on `k` >>
  simp [CL_defeqBindersFueled_def, Once CL_defeqBinders_CheckM_def,
        CL_Except_bind_ok, CL_defeqBindersInnerFueled_def] >>
  strip_tac >> Cases_on `r1` >> gvs [] >>
  Cases_on `CL_Expr_binderPairQ lam bd1 bd2` >> gvs [] >>
  PairCases_on `x` >> gvs [GSYM ADD1] >> metis_tac []
QED

Theorem liftFueled_CheckM_ok:
  CL_liftFueled_CheckM what opt = CL_Except_ok v <=> opt = SOME v
Proof
  Cases_on `opt` >> simp [CL_liftFueled_CheckM_def]
QED

(* Lean: ConLeche.Rules.quickDefEq_inv  Verify_Rules_DefEqStepInv.lean:129 *)
Theorem CL_Rules_quickDefEq_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_quickDefEqFueled mu eager env fuel d a b = CL_Except_ok (SOME T) ==>
    CL_Rules_QuickExit mu eager env fuel d a b
Proof
  rpt gen_tac >> Cases_on `a = b` >- gvs [CL_Rules_QuickExit_refl] >>
  simp [CL_quickDefEqFueled_def, CL_quickDefEq_CheckM_def] >>
  Cases_on `a` >> simp [] >> Cases_on `b` >>
  rw [CL_Except_bind_ok, liftFueled_CheckM_ok] >> gvs [] >>
  metis_tac [CL_Rules_QuickExit_sort, CL_Rules_QuickExit_lit,
             CL_Rules_QuickExit_forallE, CL_Rules_QuickExit_lam,
             CL_defeqBindersFueled_def]
QED
