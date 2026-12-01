Theory CL3_Verify_Fueled_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_PropWhen CLT3_Kernel_PropRead CLT_Kernel_PropRead
  CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreDefs_1
  CL3_Verify_Fueled_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.familyNeverZeroAt_atF  Verify_Fueled.lean:262 *)
Theorem CL_familyNeverZeroAt_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (FF:num).
    CL_familyNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cvT caps us FF =
      CL_familyNeverZeroAt_CheckM (CL_pureFns mode eager env FF).whnf cvT caps us
Proof

  simp [CL_familyNeverZeroAt_FueledM_def, CL_familyNeverZeroAt_CheckM_def, COND_RAND, COND_RATOR, CL_FueledM_pure_def, CL_formerNeverZeroAt_atF]
QED

(* Lean: ConLeche.iotaCaseAt_atF  Verify_Fueled.lean:270 *)
Theorem CL_iotaCaseAt_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (isK:bool) (induct:CL_Name) (us:CL_Level list) (FF:num).
    CL_iotaCaseAt_FueledM (CL_fueledFns mode eager env).whnf (CL_Env_findQ env) isK induct us FF =
      CL_iotaCaseAt_CheckM (CL_pureFns mode eager env FF).whnf (CL_Env_findQ env) isK induct us
Proof

  simp [CL_iotaCaseAt_FueledM_def, CL_iotaCaseAt_CheckM_def, COND_RAND, COND_RATOR, CL_FueledM_pure_def, CL_iotaCase3At_atF]
QED

(* Lean: ConLeche.projGuardSort_atF  Verify_Fueled.lean:278 *)
Theorem CL_projGuardSort_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (FF:num).
    CL_projGuardSort_FueledM (CL_fueledFns mode eager env).whnf cvT caps us FF =
      CL_projGuardSort_CheckM (CL_pureFns mode eager env FF).whnf cvT caps us
Proof

  rpt gen_tac >> Cases_on `CL_formerResSort cvT.type` >>
    simp [CL_projGuardSort_FueledM_def, CL_projGuardSort_CheckM_def, CL_FueledM_pure_def,
          CL_FueledM_bind_def, CL_formerSortLoop_atF] >>
    AP_TERM_TAC >> ABS_TAC >> Cases_on `r` >> simp [CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.checkProjGuard_atF  Verify_Fueled.lean:288 *)
Theorem CL_checkProjGuard_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (entry:CL_ProjEntry) (us:CL_Level list) (FF:num).
    CL_checkProjGuard_FueledM (CL_fueledFns mode eager env).inferIO (CL_fueledFns mode eager env).whnf env entry us
      FF =
      CL_checkProjGuard_CheckM (CL_pureFns mode eager env FF).inferIO (CL_pureFns mode eager env FF).whnf
        env
        entry
        us
Proof

  rpt gen_tac >> Cases_on `CL_Env_findQ env entry.structName` >>
    TRY (Cases_on `x`) >>
    simp [CL_checkProjGuard_FueledM_def, CL_checkProjGuard_CheckM_def, CL_FueledM_throw_def,
          CL_FueledM_bind_def, CL_projGuardSort_atF] >>
    AP_TERM_TAC >> ABS_TAC >> Cases_on `r` >>
    simp [CL_FueledM_pure_def] >> BasicProvers.TOP_CASE_TAC >>
    simp [CL_FueledM_throw_def, CL_checkGuardRows_atF]
QED

(* Evaluate the entry-point projections without unfolding the whole record:
   the atF lemmas for subsidiary routines still match the folded record. *)
val atF_projections = CONJUNCTS (prove (
  ``(!mode eager env d e FF.
       (CL_fueledFns mode eager env).inferIO d e FF = (CL_pureFns mode eager env FF).inferIO d e) /\
    (!mode eager env d e FF.
       (CL_fueledFns mode eager env).infer d e FF = (CL_pureFns mode eager env FF).infer d e) /\
    (!mode eager env d e FF.
       (CL_fueledFns mode eager env).whnf d e FF = (CL_pureFns mode eager env FF).whnf d e) /\
    (!mode eager env d a b FF.
       (CL_fueledFns mode eager env).defeq d a b FF = (CL_pureFns mode eager env FF).defeq d a b)``,
  simp [CL_fueledFns_def, CL_inferTypeIO_def, CL_inferTypeCore_def, CL_whnf_def, CL_isDefEqCore_def]));

fun atF_tac rules =
  let val ss = rules @ atF_projections @
        [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
         CL_liftFueled_atF, COND_RATOR]
  in rpt (CHANGED_TAC (simp ss) ORELSE (AP_TERM_TAC >> ABS_TAC) ORELSE
          CHANGED_TAC BasicProvers.TOP_CASE_TAC)
  end;

(* Lean: ConLeche.proofIrrel_atF  Verify_Fueled.lean:304 *)
Theorem CL_proofIrrel_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b FF =
      CL_proofIrrel_CheckM (CL_pureFns mode eager env FF) d a b
Proof

  rpt gen_tac >> atF_tac [CL_proofIrrel_FueledM_def, CL_proofIrrel_CheckM_def]
QED

(* Lean: ConLeche.propIrrel_atF  Verify_Fueled.lean:310 *)
Theorem CL_propIrrel_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_propIrrel_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_propIrrel_CheckM (CL_pureFns mode eager env FF) env d a b
Proof

  rpt gen_tac >> atF_tac [CL_propIrrel_FueledM_def, CL_propIrrel_CheckM_def]
QED

(* Lean: ConLeche.structEtaCertWith_atF  Verify_Fueled.lean:316 *)
Theorem CL_structEtaCertWith_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (FF:num).
    CL_structEtaCertWith_FueledM (CL_fueledFns mode eager env) env d a b wtb FF =
      CL_structEtaCertWith_CheckM (CL_pureFns mode eager env FF) env d a b wtb
Proof

  rpt gen_tac >> atF_tac [CL_structEtaCertWith_FueledM_def, CL_structEtaCertWith_CheckM_def, CL_defEqList_atF]
QED

(* Lean: ConLeche.etaCert_atF  Verify_Fueled.lean:322 *)
Theorem CL_etaCert_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (ty:CL_Expr) (body:CL_Expr) (b:CL_Expr) (FF:num).
    CL_etaCert_FueledM mi (CL_fueledFns mode eager env) env d ty body b FF =
      CL_etaCert_CheckM mi (CL_pureFns mode eager env FF) env d ty body b
Proof

  rpt gen_tac >> atF_tac [CL_etaCert_FueledM_def, CL_etaCert_CheckM_def]
QED

(* Lean: ConLeche.structEtaFull_atF  Verify_Fueled.lean:356 *)
Theorem CL_structEtaFull_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_structEtaFull_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_structEtaFull_CheckM (CL_pureFns mode eager env FF) env d a b
Proof

  rpt gen_tac >> atF_tac [CL_structEtaFull_FueledM_def, CL_structEtaFull_CheckM_def, CL_structEtaCertWith_atF]
QED

(* Lean: ConLeche.structEtaExpand_atF  Verify_Fueled.lean:362 *)
Theorem CL_structEtaExpand_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
    CL_structEtaExpand_FueledM (CL_fueledFns mode eager env) env k d a b t FF =
      CL_structEtaExpand_CheckM (CL_pureFns mode eager env FF) env k d a b t
Proof

  Induct_on `k` >> rpt gen_tac >> Cases_on `t` >>
    simp [CL_structEtaExpand_FueledM_def, CL_structEtaExpand_CheckM_def,
          CL_FueledM_pure_def, CL_structEtaFull_atF]
QED

(* Lean: ConLeche.structEtaCert_atF  Verify_Fueled.lean:371 *)
Theorem CL_structEtaCert_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_structEtaCert_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_structEtaCert_CheckM (CL_pureFns mode eager env FF) env d a b
Proof

  rpt gen_tac >> atF_tac [CL_structEtaCert_FueledM_def, CL_structEtaCert_CheckM_def, CL_structEtaFull_atF, CL_structEtaExpand_atF]
QED

(* Lean: ConLeche.isPropType_atF  Verify_Fueled.lean:388 *)
Theorem CL_isPropType_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (TT:CL_Expr) (FF:num).
    CL_isPropType_FueledM (CL_fueledFns mode eager env) d TT FF =
      CL_isPropType_CheckM (CL_pureFns mode eager env FF) d TT
Proof

  rpt gen_tac >> atF_tac [CL_isPropType_FueledM_def, CL_isPropType_CheckM_def]
QED

(* Lean: ConLeche.unitLikeFields_atF  Verify_Fueled.lean:393 *)
Theorem CL_unitLikeFields_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (ul a0 a1)) ==>
    (!(ul':num -> CL_Expr -> (CL_CheckError, bool) CL_Except) (FF:num).
       (!(d:num) (e:CL_Expr). ul d e FF = ul' d e) ==>
       (!(n:num) (d:num) (t:CL_Expr).
          CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d t FF =
            CL_unitLikeFields_CheckM (CL_pureFns mode eager env FF) ul' n d t))
Proof

  rpt strip_tac >> qid_spec_tac `t` >> qid_spec_tac `d` >> Induct_on `n` >>
    rpt gen_tac >> Cases_on `t` >>
    atF_tac [CL_unitLikeFields_FueledM_def, CL_unitLikeFields_CheckM_def, CL_isPropType_atF]
QED

(* Lean: ConLeche.unitLikeStruct_atF  Verify_Fueled.lean:413 *)
Theorem CL_unitLikeStruct_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (ul a0 a1)) ==>
    (!(ul':num -> CL_Expr -> (CL_CheckError, bool) CL_Except) (FF:num).
       (!(d:num) (e:CL_Expr). ul d e FF = ul' d e) ==>
       (!(d:num) (w:CL_Expr).
          CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul env d w FF =
            CL_unitLikeStruct_CheckM (CL_pureFns mode eager env FF) ul' env d w))
Proof

  rpt strip_tac >> Cases_on `CL_unitLikeShape env w` >>
    simp [CL_unitLikeStruct_FueledM_def, CL_unitLikeStruct_CheckM_def, CL_FueledM_pure_def] >>
    PairCases_on `x` >> simp [] >> irule CL_unitLikeFields_atF >> simp []
QED
