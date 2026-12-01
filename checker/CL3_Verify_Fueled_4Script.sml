Theory CL3_Verify_Fueled_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_Level
  CLT_Kernel_PropRead CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fueled_fields_atF:
  (CL_fueledFns mode eager env).whnfCore cheap d e FF =
  (CL_pureFns mode eager env FF).whnfCore cheap d e /\
  (CL_fueledFns mode eager env).whnf d e FF =
  (CL_pureFns mode eager env FF).whnf d e /\
  (CL_fueledFns mode eager env).infer d e FF =
  (CL_pureFns mode eager env FF).infer d e /\
  (CL_fueledFns mode eager env).inferIO d e FF =
  (CL_pureFns mode eager env FF).inferIO d e /\
  (CL_fueledFns mode eager env).defeq d a b FF =
  (CL_pureFns mode eager env FF).defeq d a b /\
  (CL_fueledFns mode eager env).defeqE d a b FF =
  (CL_pureFns mode eager env FF).defeqE d a b
Proof
  simp [CL_fueledFns_def, CL_whnfCore_def, CL_whnf_def, CL_inferTypeCore_def,
        CL_inferTypeIO_def, CL_isDefEqCore_def]
QED

val atF_base = [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
                fueled_fields_atF, COND_RATOR, LET_THM];

(* Evaluate at the fixed fuel, descending into matching bind continuations
   before splitting any constructor matches. *)
fun atF_walk ths =
  let val norm = asm_simp_tac (srw_ss()) (atF_base @ ths)
  in REPEAT (FIRST [CHANGED_TAC norm, AP_TERM_TAC, ABS_TAC,
                    BasicProvers.TOP_CASE_TAC, IF_CASES_TAC])
  end;

Theorem unitLikeFields_atF_pointwise:
  (!d e. ul d e FF = ul' d e) ==>
  !n d e. CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d e FF =
          CL_unitLikeFields_CheckM (CL_pureFns mode eager env FF) ul' n d e
Proof
  strip_tac >> Induct_on `n` >> rpt gen_tac >> Cases_on `e` >>
  asm_simp_tac (srw_ss()) (atF_base @ [CL_unitLikeFields_FueledM_def,
    CL_unitLikeFields_CheckM_def, CL_isPropType_atF])
QED

Theorem unitLikeStruct_atF_pointwise:
  (!d e. ul d e FF = ul' d e) ==>
  CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul env d w FF =
  CL_unitLikeStruct_CheckM (CL_pureFns mode eager env FF) ul' env d w
Proof
  strip_tac >> simp [CL_unitLikeStruct_FueledM_def, CL_unitLikeStruct_CheckM_def] >>
  BasicProvers.TOP_CASE_TAC >> TRY (PairCases_on `x`) >>
  simp [CL_FueledM_pure_def] >> irule unitLikeFields_atF_pointwise >> simp []
QED

(* Lean: ConLeche.unitLikeLoop_atF  Verify_Fueled.lean:423 *)
Theorem CL_unitLikeLoop_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (fuel:num) (d:num) (TT:CL_Expr).
    CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env fuel d TT FF =
      CL_unitLikeLoop_CheckM (CL_pureFns mode eager env FF) env fuel d TT
Proof
  rpt gen_tac >> qid_spec_tac `TT` >> qid_spec_tac `d` >> Induct_on `fuel` >>
  simp (atF_base @ [CL_unitLikeLoop_FueledM_def, CL_unitLikeLoop_CheckM_def]) >>
  rpt gen_tac >> AP_TERM_TAC >> ABS_TAC >> BasicProvers.TOP_CASE_TAC >>
  FIRST_PROVE [first_x_assum irule,
         irule unitLikeStruct_atF_pointwise >> first_assum ACCEPT_TAC]
QED

(* Lean: ConLeche.structUnitCert_atF  Verify_Fueled.lean:436 *)
Theorem CL_structUnitCert_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_structUnitCert_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_structUnitCert_CheckM (CL_pureFns mode eager env FF) env d a b
Proof
  simp (atF_base @ [CL_structUnitCert_FueledM_def, CL_structUnitCert_CheckM_def,
                    CL_unitLikeLoop_atF])
QED

(* Lean: ConLeche.majorToCtor_atF  Verify_Fueled.lean:450 *)
Theorem CL_majorToCtor_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr) (FF:num).
    CL_majorToCtor_FueledM mode (CL_fueledFns mode eager env) env d c isK rules e FF =
      CL_majorToCtor_CheckM mode (CL_pureFns mode eager env FF) env d c isK rules e
Proof
  rpt gen_tac >> Cases_on `rules` >> TRY (Cases_on `t`) >>
  simp [CL_majorToCtor_FueledM_def, CL_majorToCtor_CheckM_def] >>
  atF_walk [CL_proofIrrel_atF, CL_familyNeverZeroAt_atF]
QED

(* Lean: ConLeche.litMajorToCtor_atF  Verify_Fueled.lean:487 *)
Theorem CL_litMajorToCtor_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_litMajorToCtor_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  rpt gen_tac >> Cases_on `e` >> TRY (Cases_on `C`) >>
  simp (atF_base @ [CL_litMajorToCtor_FueledM_def, CL_litMajorToCtor_CheckM_def])
QED

(* Lean: ConLeche.prepareMajor_atF  Verify_Fueled.lean:493 *)
Theorem CL_prepareMajor_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (c:CL_Name) (isK:bool) (rules:CL_RecRule list) (e:CL_Expr) (FF:num).
    CL_prepareMajor_FueledM mode (CL_fueledFns mode eager env) env d c isK rules e FF =
      CL_prepareMajor_CheckM mode (CL_pureFns mode eager env FF) env d c isK rules e
Proof
  rpt gen_tac >> atF_walk [CL_prepareMajor_FueledM_def, CL_prepareMajor_CheckM_def,
                            CL_majorToCtor_atF, CL_litMajorToCtor_atF]
QED

(* Lean: ConLeche.projLitToCtor_atF  Verify_Fueled.lean:510 *)
Theorem CL_projLitToCtor_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_projLitToCtor_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_projLitToCtor_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  rpt gen_tac >> Cases_on `e` >> TRY (Cases_on `C`) >>
  simp (atF_base @ [CL_projLitToCtor_FueledM_def, CL_projLitToCtor_CheckM_def])
QED

(* Lean: ConLeche.stuckIrrel_atF  Verify_Fueled.lean:552 *)
Theorem CL_stuckIrrel_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_stuckIrrel_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_stuckIrrel_CheckM (CL_pureFns mode eager env FF) env d a b
Proof
  simp (atF_base @ [CL_stuckIrrel_FueledM_def, CL_stuckIrrel_CheckM_def,
                    CL_structEtaCert_atF, CL_structUnitCert_atF, CL_proofIrrel_atF])
QED

(* Lean: ConLeche.iotaRec_atF  Verify_Fueled.lean:558 *)
Theorem CL_iotaRec_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d e FF =
      CL_iotaRec_CheckM mode (CL_pureFns mode eager env FF) env d e
Proof
  rpt gen_tac >>
  atF_walk [CL_iotaRec_FueledM_def, CL_iotaRec_CheckM_def, CL_prepareMajor_atF,
            CL_iotaCertsFull_atF, CL_iotaIndexOk_atF, CL_defEqList_atF,
            CL_iotaCaseAt_atF, CL_liftFueled_atF]
QED

(* Lean: ConLeche.reduceProjCore_atF  Verify_Fueled.lean:564 *)
Theorem CL_reduceProjCore_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr) (FF:num).
    CL_reduceProjCore_FueledM mi (CL_fueledFns mode eager env) env d sn i e FF =
      CL_reduceProjCore_CheckM mi (CL_pureFns mode eager env FF) env d sn i e
Proof
  rpt gen_tac >>
  atF_walk [CL_reduceProjCore_FueledM_def, CL_reduceProjCore_CheckM_def,
            CL_projLitToCtor_atF]
QED

(* Lean: ConLeche.defeqBindersInner_atF  Verify_Fueled.lean:570 *)
Theorem CL_defeqBindersInner_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (lam:bool) (d:num) (b1:CL_Expr) (b2:CL_Expr) (FF:num).
    CL_defeqBindersInner_FueledM mi (CL_fueledFns mode eager env) lam d b1 b2 FF =
      CL_defeqBindersInner_CheckM mi (CL_pureFns mode eager env FF) lam d b1 b2
Proof
  simp (atF_base @ [CL_defeqBindersInner_FueledM_def, CL_defeqBindersInner_CheckM_def])
QED

(* Lean: ConLeche.defeqDomain_atF  Verify_Fueled.lean:576 *)
Theorem CL_defeqDomain_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr) (FF:num).
    CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d fvs ty1 ty2 dom2 FF =
      CL_defeqDomain_CheckM (CL_pureFns mode eager env FF) d fvs ty1 ty2 dom2
Proof
  simp (atF_base @ [CL_defeqDomain_FueledM_def, CL_defeqDomain_CheckM_def])
QED

(* Lean: ConLeche.defeqBinders_atF  Verify_Fueled.lean:582 *)
Theorem CL_defeqBinders_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (lam:bool) (FF:num) (k:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
    CL_defeqBinders_FueledM mi (CL_fueledFns mode eager env) lam k d fvs ty1 body1 ty2 body2 FF =
      CL_defeqBinders_CheckM mi (CL_pureFns mode eager env FF) lam k d fvs ty1 body1 ty2 body2
Proof
  rpt gen_tac >> qid_spec_tac `body2` >> qid_spec_tac `ty2` >>
  qid_spec_tac `body1` >> qid_spec_tac `ty1` >> qid_spec_tac `fvs` >>
  qid_spec_tac `d` >> Induct_on `k` >> rpt gen_tac >>
  simp [Once CL_defeqBinders_FueledM_def, Once CL_defeqBinders_CheckM_def] >>
  atF_walk [CL_defeqDomain_atF, CL_defeqBindersInner_atF]
QED

(* Lean: ConLeche.quickDefEq_atF  Verify_Fueled.lean:599 *)
Theorem CL_quickDefEq_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_quickDefEq_FueledM mi (CL_fueledFns mode eager env) d a b FF =
      CL_quickDefEq_CheckM mi (CL_pureFns mode eager env FF) d a b
Proof
  let val norm = simp (atF_base @ [CL_quickDefEq_FueledM_def,
      CL_quickDefEq_CheckM_def, CL_liftFueled_atF, CL_defeqBinders_atF])
  in rpt gen_tac >> Cases_on `a` >> norm >> Cases_on `b` >> norm end
QED

(* Lean: ConLeche.defeqOffset_atF  Verify_Fueled.lean:605 *)
Theorem CL_defeqOffset_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqOffset_FueledM (CL_fueledFns mode eager env) d a b FF =
      CL_defeqOffset_CheckM (CL_pureFns mode eager env FF) d a b
Proof
  rpt gen_tac >>
  atF_walk [CL_defeqOffset_FueledM_def, CL_defeqOffset_CheckM_def]
QED
