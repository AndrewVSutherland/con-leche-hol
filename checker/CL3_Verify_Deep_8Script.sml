Theory CL3_Verify_Deep_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Level
  CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Verify_Shift CL_Verify_StrLitExpr_1
  CL_Verify_Shift_1 CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_IotaReduct_1 CL3_Verify_StrLitExpr_1 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep8_find_mem[local]:
  !ls P x. FIND P ls = SOME x ==> MEM x ls
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Theorem deep8_rule_rhs[local]:
  CL_EnvWF env /\
  CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  FIND (\r:CL_RecRule. r.ctor = cj) rules = SOME r ==>
  ~CL_Expr_hasFvar r.rhs
Proof
  strip_tac >> drule CL_Env_findQ_mem >> strip_tac >>
  drule deep8_find_mem >> strip_tac >>
  fs [CL_EnvWF_def] >>
  qpat_x_assum `!c. MEM c env.consts ==> CL_ConstWF env c` (drule_then mp_tac) >>
  simp [CL_ConstWF_def] >> metis_tac []
QED

(* Lean: ConLeche.iotaRec_WScoped  Verify_Deep.lean:1274 *)
Theorem CL_iotaRec_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (e'':CL_Expr).
       CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env d e = CL_Except_ok (SOME e'') ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_WScoped d e'')
Proof
  rpt strip_tac >>
  drule (REWRITE_RULE [CL_iotaRecFueled_def] CL_iotaRec_inv) >>
  strip_tac >> gvs [] >>
  `~CL_Expr_hasFvar r.rhs` by metis_tac [deep8_rule_rhs] >>
  `mI < LENGTH (CL_Expr_getAppArgs e)` by simp [] >>
  `MEM (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))
       (CL_Expr_getAppArgs e)` by metis_tac [CL_getD_mem] >>
  `CL_Expr_WScoped d (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))` by
    metis_tac [CL_Expr_WScoped_getAppArgs] >>
  `CL_Expr_WScoped d major` by metis_tac [CL_prepareMajorFueled_WScoped] >>
  irule CL_RecRule_iotaReduct_WScoped >> simp [MEM_APPEND] >>
  metis_tac [MEM_TAKE, MEM_DROP_IMP, CL_Expr_WScoped_getAppArgs]
QED

(* Lean: ConLeche.litMajorToCtor_shift  Verify_Deep.lean:1299 *)
Theorem CL_litMajorToCtor_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (CL_Expr_shiftFrom p)
              (CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env d e)))
Proof
  rpt strip_tac >>
  `CL_WhnfShift mode eager env fuel` by fs [CL_ShiftClaims_def] >>
  Cases_on `e` >> TRY (rename1 `CL_Expr_lit ll` >> Cases_on `ll`) >>
  simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_litMajorToCtor_CheckM_def,
        CL_Except_map_def, GSYM CL_litToCtorIfNat_shiftFrom] >>
  Cases_on `CL_strLitStored env` >> simp [CL_Except_map_def, CL_Expr_shiftFrom_def] >>
  rename1 `CL_strLitToConstructor str` >>
  fs [CL_WhnfShift_def] >>
  first_x_assum (qspecl_then [`p`, `d`] mp_tac) >>
  simp [] >> disch_then (qspec_then `CL_strLitToConstructor str` mp_tac) >>
  simp [CL_strLitToConstructor_WScoped, CL_strLitToConstructor_shiftFrom, CL_whnf_def,
        CL_Except_map_def]
QED

(* Lean: ConLeche.projLitToCtor_shift  Verify_Deep.lean:1361 *)
Theorem CL_projLitToCtor_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_projLitToCtor_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (CL_Expr_shiftFrom p)
              (CL_projLitToCtor_CheckM (CL_pureFns mode eager env fuel) env d e)))
Proof
  rpt strip_tac >>
  `CL_WhnfShift mode eager env fuel` by fs [CL_ShiftClaims_def] >>
  Cases_on `e` >> TRY (rename1 `CL_Expr_lit ll` >> Cases_on `ll`) >>
  simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_projLitToCtor_CheckM_def,
        CL_Except_map_def] >>
  Cases_on `CL_strLitStored env` >> simp [CL_Except_map_def, CL_Expr_shiftFrom_def] >>
  rename1 `CL_strLitToConstructor str` >>
  fs [CL_WhnfShift_def] >>
  first_x_assum (qspecl_then [`p`, `d`] mp_tac) >>
  simp [] >> disch_then (qspec_then `CL_strLitToConstructor str` mp_tac) >>
  simp [CL_strLitToConstructor_WScoped, CL_strLitToConstructor_shiftFrom, CL_whnf_def,
        CL_Except_map_def]
QED

(* Lean: ConLeche.reduceProjCore_shift  Verify_Deep.lean:1394 *)
Theorem CL_reduceProjCore_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(sn:CL_Name) (i:num) (c:CL_Expr).
          CL_Expr_WScoped d c ==>
          CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) sn i
            (CL_Expr_shiftFrom p c) =
            CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
              (CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env d sn i c)))
Proof
  rpt strip_tac >>
  simp [CL_reduceProjCore_CheckM_def, CL_projLitToCtor_shift] >>
  Cases_on `CL_projLitToCtor_CheckM (CL_pureFns mode eager env fuel) env d c` >>
  simp [CL_Except_bind_simps, CL_Except_map_def] >>
  Cases_on `CL_Env_findProjQ env sn i` >> simp [CL_Except_map_def] >>
  simp [CL_Expr_getAppFn_shiftFrom] >>
  rename1 `CL_Expr_getAppFn e` >> Cases_on `CL_Expr_getAppFn e` >>
  simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_Expr_getAppArgs_shiftFrom,
        CL_projCertAt_shift, CL_getD_map_shiftFrom] >>
  rpt IF_CASES_TAC >> simp [CL_Except_map_def]
QED

(* Lean: ConLeche.iotaIndexOk_shift  Verify_Deep.lean:1423 *)
Theorem CL_iotaIndexOk_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr).
          ~CL_Expr_hasFvar tyCtor ==>
          (!(margs:CL_Expr list) (idx:CL_Expr list).
             (!(x:CL_Expr). MEM x margs ==> CL_Expr_WScoped d x) ==>
             (!(x:CL_Expr). MEM x idx ==> CL_Expr_WScoped d x) ==>
             CL_iotaIndexOk_CheckM (CL_pureFns mode eager env fuel) env (d + 1) mI rP cnP tyCtor
               (MAP (CL_Expr_shiftFrom p) margs)
               (MAP (CL_Expr_shiftFrom p) idx) =
               CL_iotaIndexOk_CheckM (CL_pureFns mode eager env fuel) env d mI rP cnP tyCtor margs idx)))
Proof
  rpt strip_tac >>
  Cases_on `mI = rP` >> simp [CL_iotaIndexOk_CheckM_def] >>
  `CL_piResidual tyCtor (MAP (CL_Expr_shiftFrom p) margs) =
   OPTION_MAP (CL_Expr_shiftFrom p) (CL_piResidual tyCtor margs)` by
    (mp_tac (Q.SPECL [`p`, `margs`, `tyCtor`] CL_piResidual_shiftFrom) >>
     simp [CL_Expr_shiftFrom_eq_self_of_not_hasFvar]) >>
  Cases_on `CL_piResidual tyCtor margs` >> gvs [] >>
  simp [CL_Expr_getAppArgs_shiftFrom, GSYM MAP_DROP] >>
  rename1 `CL_Expr_getAppArgs residual` >>
  `CL_Expr_WScoped d residual` by
    metis_tac [CL_piResidual_WScoped, CL_Expr_WScoped_of_not_hasFvar] >>
  irule CL_defEqList_shift >> simp [] >>
  metis_tac [CL_Expr_WScoped_getAppArgs, MEM_DROP_IMP]
QED

(* Lean: ConLeche.isStrLit_shiftFrom  Verify_Deep.lean:1450 *)
Theorem CL_isStrLit_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isStrLit (CL_Expr_shiftFrom p e) <=> CL_Expr_isStrLit e
Proof
  rpt gen_tac >> Cases_on `e` >> TRY (rename1 `CL_Expr_lit ll` >> Cases_on `ll`) >>
  simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_Expr_isStrLit_def]
QED
