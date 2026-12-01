Theory CL3_Verify_InferLeaves_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CL_Verify_InferLemmas_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps
  CL_Verify_IotaReduct_1 CL_Verify_Shift_2 CLT_Kernel_Level CL_Verify_EnvWF_1 CL_Verify_InferLeaves_2
  CLT3_Kernel_Core CLT_Verify_EnvWF CL_Verify_StrLitExpr_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_IotaReduct_1 CL3_Verify_InferLeaves_1
  CL3_Verify_InferLeaves_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


Theorem CL_whnfPres_find_mem[local]:
  !xs (P:'a -> bool) x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

Theorem CL_whnfPres_rule_info[local]:
  CL_EnvWF env /\
  CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  FIND (\r:CL_RecRule. r.ctor = cj) rules = SOME r ==>
  rP <= mI /\ CL_Expr_looseBVarsBounded 0 r.rhs
Proof
  strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >>
  drule CL_whnfPres_find_mem >> strip_tac >>
  fs [CL_EnvWF_def] >>
  `CL_RuleWF (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
   CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by metis_tac [] >>
  fs [CL_RuleWF_def,CL_ConstWF_def] >> metis_tac []
QED

Theorem CL_whnfPres_major[local]:
  (!d e e'. CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
            CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 e') ==>
  CL_prepareMajorFueled mode eager env fuel d c isK rules a = CL_Except_ok m ==>
  CL_Expr_looseBVarsBounded 0 a ==> CL_Expr_looseBVarsBounded 0 m
Proof
  rpt disch_tac >>
  drule_then (mp_tac o Q.SPEC `CL_Expr_looseBVarsBounded 0`) CL_prepareMajorFueled_ind >>
  simp [] >> impl_tac >- (
    conj_tac >- metis_tac [] >> conj_tac
    >- (rpt strip_tac >> drule CL_litMajorToCtorFueled_inv >>
        metis_tac [CL_litToCtorIfNat_looseBVars,CL_strLitToConstructor_looseBVars]) >>
    rpt strip_tac >> drule CL_majorToCtor_inv >> strip_tac >> fs []) >>
  simp []
QED

Theorem CL_whnfPres_iota[local]:
  CL_EnvWF env ==>
  (!d e e'. CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
            CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 e') ==>
  CL_iotaRecFueled mode eager env fuel d e = CL_Except_ok (SOME out) ==>
  CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 out
Proof
  rpt disch_tac >> drule CL_iotaRec_inv >> strip_tac >>
  `MEM (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))
       (CL_Expr_getAppArgs e)` by (irule CL_getD_mem >> simp []) >>
  `CL_Expr_looseBVarsBounded 0 (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))`
    by metis_tac [CL_looseBVarsBounded_getAppArgs] >>
  `CL_Expr_looseBVarsBounded 0 major` by (
    qpat_x_assum `!d e e'. CL_whnf _ _ _ _ d e = _ ==> _` (fn ih =>
      qpat_x_assum `CL_prepareMajorFueled _ _ _ _ _ _ _ _ _ = _` (fn prep =>
        mp_tac (MATCH_MP (MATCH_MP CL_whnfPres_major ih) prep))) >>
    simp []) >>
  drule_all CL_whnfPres_rule_info >> strip_tac >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >>
  irule CL_RecRule_iotaReduct_closed >>
  conj_tac >- (simp [MEM_APPEND] >> metis_tac [MEM_TAKE,MEM_DROP_IMP,CL_looseBVarsBounded_getAppArgs]) >>
  conj_tac >- (irule CL_iotaVals_length >> simp [] >> decide_tac) >>
  first_assum ACCEPT_TAC
QED

Theorem CL_whnfPres_inst[local]:
  CL_Expr_looseBVarsBounded 0 a ==> CL_Expr_looseBVarsBounded 1 b ==>
  CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 b a 0)
Proof
  disch_tac >>
  qspecl_then [`b`,`0`] mp_tac (UNDISCH (Q.SPEC `a` CL_Expr_looseBVarsBounded_instantiate1_gen)) >>
  simp []
QED

Theorem CL_whnfPres_proj[local]:
  (!d x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
           CL_Expr_looseBVarsBounded 0 x ==> CL_Expr_looseBVarsBounded 0 y) ==>
  CL_reduceProjCoreFueled mode eager env fuel d sn i c = CL_Except_ok (SOME m) ==>
  CL_Expr_looseBVarsBounded 0 c ==> CL_Expr_looseBVarsBounded 0 m
Proof
  mp_tac (Q.SPECL [`mode`,`eager`,`env`,`fuel`,`d`,`sn`,`i`,`c`,`m`,
                   `CL_Expr_looseBVarsBounded 0`] CL_reduceProjCore_pres) >>
  simp [CL_strLitToConstructor_looseBVars] >>
  metis_tac [CL_looseBVarsBounded_getAppArgs]
QED


(* Lean: ConLeche.whnfPres_looseBVars  Verify_InferLeaves.lean:516 *)
Theorem CL_whnfPres_looseBVars:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num).
       (!(c:bool) (d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnfCore mode eager env fuel d e c = CL_Except_ok e' ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_looseBVarsBounded 0 e') /\
       (!(d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_looseBVarsBounded 0 e'))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `fuel`
  >- simp [CL_whnfCore_zero,CL_whnf_zero] >>
  PURE_REWRITE_TAC [ADD1] >>
  qpat_x_assum `_ /\ _` strip_assume_tac >> conj_tac
  >- (rpt gen_tac >> Cases_on `e` >>
      TRY (simp [CL_whnfCore_succ,CL_whnfCoreBody_CheckM_def] >> NO_TAC)
      >| [
        rpt disch_tac >>
        qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_app _ _)`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Expr_looseBVarsBounded_def]) >>
        drule CL_whnf_app_inv >>
        disch_then (qx_choose_then `ff` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) >>
        `CL_Expr_looseBVarsBounded 0 ff` by metis_tac [] >>
        disch_then strip_assume_tac
        >| [
          qpat_x_assum `ff = CL_Expr_lam _ _` SUBST_ALL_TAC >>
          qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_lam _ _)`
            (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Expr_looseBVarsBounded_def]) >>
          metis_tac [CL_whnfPres_inst],
          qpat_x_assum `!d e e'. CL_whnf _ _ _ _ d e = _ ==> _` (fn ih =>
            qpat_x_assum `CL_iotaRecFueled _ _ _ _ _ _ = _` (fn h =>
              mp_tac (MATCH_MP (MATCH_MP (MATCH_MP CL_whnfPres_iota
                (ASSUME ``CL_EnvWF env``)) ih) h))) >>
          PURE_REWRITE_TAC [CL_Expr_looseBVarsBounded_def] >> metis_tac [],
          qpat_x_assum `e' = CL_Expr_app _ _` SUBST_ALL_TAC >>
          PURE_REWRITE_TAC [CL_Expr_looseBVarsBounded_def] >> metis_tac []],
        rpt disch_tac >> drule CL_whnfCore_letE_inv >>
        qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_letE _ _ _)`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Expr_looseBVarsBounded_def]) >>
        metis_tac [CL_whnfPres_inst],
        rpt disch_tac >>
        qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_proj _ _ _)`
          (assume_tac o PURE_REWRITE_RULE [CL_Expr_looseBVarsBounded_def]) >>
        drule CL_whnf_proj_inv >> strip_tac >>
        TRY (qpat_x_assum `e' = CL_Expr_proj _ _ _` SUBST_ALL_TAC >>
             PURE_REWRITE_TAC [CL_Expr_looseBVarsBounded_def] >> first_assum ACCEPT_TAC >> NO_TAC) >>
        `CL_Expr_looseBVarsBounded 0 e2` by metis_tac [] >>
        qpat_x_assum `!d e e'. CL_whnf _ _ _ _ d e = _ ==> _` (fn ih =>
          qpat_x_assum `CL_reduceProjCoreFueled _ _ _ _ _ _ _ _ = _` (fn h =>
            mp_tac (MATCH_MP (MATCH_MP CL_whnfPres_proj ih) h))) >>
        metis_tac []]) >>
  `!n d e e'. CL_whnfLoop_CheckM (CL_pureFns mode eager env fuel) env d n e =
                 CL_Except_ok e' ==>
              CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 e'` by (
    Induct >> simp [Once CL_whnfLoop_CheckM_def] >>
    rpt gen_tac >> disch_tac >> disch_tac >>
    drule CL_whnfStep_inv >> strip_tac >>
    `CL_Expr_looseBVarsBounded 0 e1` by metis_tac []
    >| [
      drule CL_reduceNat_inv >> strip_tac >> fs [CL_Expr_looseBVarsBounded_def],
      drule CL_reduceNat_inv >> strip_tac >> fs [] >>
      metis_tac [CL_Expr_looseBVarsBounded_def],
      metis_tac [CL_unfoldDefinition_looseBVars],
      fs []]) >>
  PURE_REWRITE_TAC [CL_whnf_succ,CL_whnfBody_CheckM_def] >>
  qpat_x_assum `!n d e e'. CL_whnfLoop_CheckM _ _ d n e = _ ==> _`
    (ACCEPT_TAC o Q.SPEC `CL_whnfLoopFuel`)
QED
