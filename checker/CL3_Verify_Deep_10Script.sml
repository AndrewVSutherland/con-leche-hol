Theory CL3_Verify_Deep_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_InferLemmas_1 CLT_Kernel_PropRead CL_Verify_EnvWF_1
  CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Verify_InstSpine_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_IotaReduct_1 CL3_Verify_Deep_1
  CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7
  CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem iota_except_map_simps[local]:
  CL_Except_map f (CL_Except_error e) = CL_Except_error e /\
  CL_Except_map f (CL_Except_ok x) = CL_Except_ok (f x) /\
  CL_Except_map f (CL_Except_bind m k) =
    CL_Except_bind m (\x. CL_Except_map f (k x)) /\
  CL_Except_map f (if b then ma else mb) =
    (if b then CL_Except_map f ma else CL_Except_map f mb)
Proof
  Cases_on ‘m’ >> Cases_on ‘b’ >> simp [CL_Except_map_def, CL_Except_bind_def]
QED

Theorem iota_find_mem[local]:
  !xs P x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Theorem iota_const_wf[local]:
  CL_EnvWF env /\ CL_Env_findQ env c = SOME ci ==> CL_ConstWF env ci
Proof
  rw [CL_EnvWF_def] >> metis_tac [CL_Env_findQ_mem]
QED

Theorem iota_rec_rule_closed[local]:
  CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules) /\ MEM rl rules ==>
  ~CL_Expr_hasFvar rl.rhs /\
  (!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
              !pin. MEM pin pins ==> ~CL_Expr_hasFvar pin)
Proof
  simp [CL_ConstWF_def] >> rw [] >>
  fs [CL_NestedRead_def] >> metis_tac []
QED

Theorem iota_reduct_map[local]:
  ~CL_Expr_hasFvar rl.rhs ==>
  CL_RecRule_iotaReduct rl lps us rP (MAP (CL_Expr_shiftFrom p) xs) =
  CL_Expr_shiftFrom p (CL_RecRule_iotaReduct rl lps us rP xs)
Proof
  strip_tac >>
  simp [CL_RecRule_iotaReduct_eq_instSpine, CL_shiftFrom_instSpine,
        CL_Expr_shiftFrom_eq_self_of_not_hasFvar,
        CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_hasFvar_lamBody]
QED

(* Lean: ConLeche.iotaRec_shift  Verify_Deep.lean:1514 *)
Theorem CL_iotaRec_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
              (CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env d e)))
Proof
  rpt strip_tac >>
  ‘!x. MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_WScoped d x’ by
    metis_tac [CL_Expr_WScoped_getAppArgs] >>
  simp [CL_iotaRec_CheckM_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on ‘CL_Expr_getAppFn e’ >>
  simp [CL_Expr_shiftFrom_def, iota_except_map_simps] >>
  TRY (rename1 ‘if p <= n then _ else _’ >> Cases_on ‘p <= n’ >> simp [iota_except_map_simps]) >>
  rename1 ‘CL_Env_findQ env c’ >>
  Cases_on ‘CL_Env_findQ env c’ >> simp [iota_except_map_simps] >>
  rename1 ‘CL_Env_findQ env c = SOME ci’ >>
  Cases_on ‘ci’ >> simp [iota_except_map_simps] >>
  rename1 ‘CL_ConstantInfo_recInfo cv mI rP isK rules’ >>
  simp [CL_Expr_getAppArgs_shiftFrom, CL_getD_map_shiftFrom] >>
  IF_CASES_TAC >> simp [iota_except_map_simps] >>
  rename1 ‘CL_Expr_getAppFn e = CL_Expr_const c us’ >>
  ‘CL_Expr_WScoped d (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))’ by
    metis_tac [CL_wscoped_getD] >>
  ‘CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) c isK rules
      (CL_Expr_shiftFrom p (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))) =
    CL_Except_map (CL_Expr_shiftFrom p)
      (CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env d c isK rules
        (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))’ by
    (irule CL_prepareMajor_shift >> simp []) >>
  Cases_on ‘CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env d c isK rules
             (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0))’ >>
  simp [iota_except_map_simps, CL_Except_bind_simps] >>
  rename1 ‘_ = CL_Except_ok major’ >>
  ‘CL_Expr_WScoped d major’ by
    metis_tac [CL_prepareMajorFueled_WScoped, CL_prepareMajorFueled_def] >>
  ‘!x. MEM x (CL_Expr_getAppArgs major) ==> CL_Expr_WScoped d x’ by
    metis_tac [CL_Expr_WScoped_getAppArgs] >>
  simp [CL_Expr_getAppFn_shiftFrom] >>
  Cases_on ‘CL_Expr_getAppFn major’ >>
  simp [CL_Expr_shiftFrom_def, iota_except_map_simps] >>
  TRY (rename1 ‘if p <= n then _ else _’ >> Cases_on ‘p <= n’ >> simp [iota_except_map_simps]) >>
  rename1 ‘CL_Env_findQ env cj’ >>
  Cases_on ‘CL_Env_findQ env cj’ >> simp [iota_except_map_simps] >>
  rename1 ‘CL_Env_findQ env cj = SOME cij’ >>
  Cases_on ‘cij’ >> simp [iota_except_map_simps] >>
  rename1 ‘CL_ConstantInfo_ctorInfo cvj cnP cnF induct’ >>
  rename1 ‘CL_Expr_getAppFn major = CL_Expr_const cj usj’ >>
  Cases_on ‘FIND (\r:CL_RecRule. r.ctor = cj) rules’ >> simp [iota_except_map_simps] >>
  rename1 ‘FIND _ rules = SOME rl’ >>
  simp [CL_Expr_getAppArgs_shiftFrom] >>
  IF_CASES_TAC >> simp [iota_except_map_simps] >>
  ‘MEM rl rules’ by metis_tac [iota_find_mem] >>
  ‘CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)’ by
    metis_tac [iota_const_wf] >>
  ‘~CL_Expr_hasFvar (rl:CL_RecRule).rhs /\
   (!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
               !pin. MEM pin pins ==> ~CL_Expr_hasFvar pin)’ by
    (irule iota_rec_rule_closed >> metis_tac []) >>
  fs [] >>
  ‘CL_ConstWF env (CL_ConstantInfo_ctorInfo cvj cnP cnF induct)’ by
    metis_tac [iota_const_wf] >>
  ‘~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)’ by
    fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def,
        CL_Expr_hasFvar_instantiateLevelParams] >>
  qabbrev_tac ‘args = CL_Expr_getAppArgs e’ >>
  qabbrev_tac ‘margs = CL_Expr_getAppArgs major’ >>
  qabbrev_tac ‘r = CL_pureFns mode eager env fuel’ >>
  qabbrev_tac ‘s = CL_Expr_shiftFrom p’ >>
  qabbrev_tac ‘ty = CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type’ >>
  ‘FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams (MAP s args) rP) =
   FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP)’ by
    irule CL_recFireComparands_fst_congr >>
  ‘SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams (MAP s args) rP) =
   MAP s (SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP))’ by
    (qunabbrev_tac ‘s’ >> irule CL_recFireComparands_snd_shift >> simp []) >>
  ‘!x. MEM x (SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP)) ==>
       CL_Expr_WScoped d x’ by
    (mp_tac (Q.SPECL [‘cnP’, ‘d’, ‘rl’, ‘(cv:CL_ConstantVal).levelParams’, ‘us’,
                      ‘(cvj:CL_ConstantVal).levelParams’, ‘args’, ‘rP’]
                     CL_recFireComparands_snd_WScoped) >> simp []) >>
  ‘CL_defEqList_CheckM r env (d + 1) (MAP s (TAKE cnP margs))
     (MAP s (SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP))) =
   CL_defEqList_CheckM r env d (TAKE cnP margs)
     (SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP))’ by
    (unabbrev_all_tac >> irule CL_defEqList_shift >>
     simp [] >> metis_tac [MEM_TAKE]) >>
  ‘CL_iotaCertsFull_CheckM r env (d + 1) ty (MAP s margs) =
   CL_iotaCertsFull_CheckM r env d ty margs’ by
    (qunabbrev_tac ‘r’ >> qunabbrev_tac ‘s’ >>
     ‘CL_Expr_WScoped d ty’ by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
     ‘CL_Expr_shiftFrom p ty = ty’ by metis_tac [CL_Expr_shiftFrom_eq_self_of_not_hasFvar] >>
     mp_tac (Q.SPECL [‘mode’, ‘eager’, ‘env’, ‘fuel’] CL_iotaCertsFull_shift) >>
     simp [] >> disch_then (qspecl_then [‘p’, ‘d’] mp_tac) >>
     simp [] >> disch_then (qspecl_then [‘margs’, ‘ty’] mp_tac) >> simp []) >>
  ‘CL_iotaIndexOk_CheckM r env (d + 1) mI rP cnP ty (MAP s margs)
      (MAP s (DROP rP (TAKE mI args))) =
   CL_iotaIndexOk_CheckM r env d mI rP cnP ty margs (DROP rP (TAKE mI args))’ by
    (qunabbrev_tac ‘r’ >> qunabbrev_tac ‘s’ >> irule CL_iotaIndexOk_shift >>
     simp [] >> metis_tac [MEM_TAKE, MEM_DROP_IMP]) >>
  ‘CL_RecRule_iotaReduct rl cv.levelParams us rP (MAP s (TAKE rP args ++ DROP cnP margs)) =
   s (CL_RecRule_iotaReduct rl cv.levelParams us rP (TAKE rP args ++ DROP cnP margs))’ by
    (qunabbrev_tac ‘s’ >> simp [iota_reduct_map]) >>
  asm_simp_tac bool_ss [GSYM MAP_TAKE, GSYM MAP_DROP, GSYM MAP_APPEND,
                       iota_except_map_simps, OPTION_MAP_DEF]
QED
