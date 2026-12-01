Theory CL3_Verify_InferLemmas_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Verify_Shift
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT_Kernel_Env CL_Verify_InferLemmas_1
  CL_Verify_InferLemmas_2 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instPisAt_WScoped  Verify_InferLemmas.lean:2273 *)
Theorem CL_instPisAt_WScoped:
  !(d:num) (args:CL_Expr list) (ty:CL_Expr) (doms:CL_Expr list) (res:CL_Expr).
    CL_Expr_instPisAt args ty = SOME (doms, res) ==>
    CL_Expr_WScoped d ty ==>
    (!(a:CL_Expr). MEM a args ==> CL_Expr_WScoped d a) ==>
    (!(x:CL_Expr). MEM x doms ==> CL_Expr_WScoped d x) /\ CL_Expr_WScoped d res
Proof
  gen_tac >> Induct_on `args`
  >- simp [CL_Expr_instPisAt_def] >>
  rpt gen_tac >> Cases_on `ty` >> simp [CL_Expr_instPisAt_def] >>
  rename1 `CL_Expr_instPisAt args (CL_Expr_instantiate1 body a 0)` >>
  Cases_on `CL_Expr_instPisAt args (CL_Expr_instantiate1 body a 0)` >> simp [] >>
  PairCases_on `x` >> rw [] >> gvs [CL_Expr_WScoped_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.litMajorToCtorFueled_inv  Verify_InferLemmas.lean:2317 *)
Theorem CL_litMajorToCtorFueled_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e1:CL_Expr).
    CL_litMajorToCtorFueled mode eager env fuel d e = CL_Except_ok e1 ==>
    e1 = CL_litToCtorIfNat env e \/
    (?(s:CL_String).
       e = CL_Expr_lit (CL_Literal_strVal s) /\
       CL_strLitStored env /\
       CL_whnf mode eager env fuel d (CL_strLitToConstructor s) = CL_Except_ok e1)
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_litMajorToCtorFueled_def, CL_litMajorToCtor_CheckM_def] >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >>
  rw [CL_litMajorToCtor_CheckM_def, CL_litToCtorIfNat_def, CL_whnf_def]
QED

(* Lean: ConLeche.projLitToCtorFueled_inv  Verify_InferLemmas.lean:2346 *)
Theorem CL_projLitToCtorFueled_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e1:CL_Expr).
    CL_projLitToCtorFueled mode eager env fuel d e = CL_Except_ok e1 ==>
    e1 = e \/
    (?(s:CL_String).
       e = CL_Expr_lit (CL_Literal_strVal s) /\
       CL_strLitStored env /\
       CL_whnf mode eager env fuel d (CL_strLitToConstructor s) = CL_Except_ok e1)
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_projLitToCtorFueled_def, CL_projLitToCtor_CheckM_def] >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >>
  rw [CL_projLitToCtor_CheckM_def, CL_whnf_def]
QED

(* Lean: ConLeche.reduceProjCore_pres  Verify_InferLemmas.lean:2375 *)
Theorem CL_reduceProjCore_pres:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (sn:CL_Name) (i:num) (c:CL_Expr) (m:CL_Expr) (P:CL_Expr -> bool).
    (!(x:CL_Expr). P x ==> (!(y:CL_Expr). MEM y (CL_Expr_getAppArgs x) ==> P y)) ==>
    (!(x:CL_Expr) (y:CL_Expr). CL_whnf mode eager env fuel d x = CL_Except_ok y ==> P x ==> P y) ==>
    (!(s:CL_String). CL_strLitStored env ==> P (CL_strLitToConstructor s)) ==>
    CL_reduceProjCoreFueled mode eager env fuel d sn i c = CL_Except_ok (SOME m) ==>
    P c ==>
    P m
Proof
  rpt strip_tac >> drule CL_reduceProjCore_inv >> strip_tac >> gvs [] >>
  `P e3` by (drule CL_projLitToCtorFueled_inv >> metis_tac []) >>
  qpat_x_assum `!x. P x ==> _` (qspecl_then [`e3`] mp_tac) >>
  disch_then (drule_then irule) >>
  irule CL_getD_mem >> decide_tac
QED

(* Lean: ConLeche.litToCtorIfNat_WScoped  Verify_InferLemmas.lean:2391 *)
Theorem CL_litToCtorIfNat_WScoped:
  !(env:CL_Env) (d:num) (e:CL_Expr). CL_Expr_WScoped d e ==> CL_Expr_WScoped d (CL_litToCtorIfNat env e)
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_litToCtorIfNat_def] >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >>
  rw [CL_litToCtorIfNat_def, CL_natLitToConstructor_WScoped]
QED
