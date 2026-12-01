Theory CL3_Verify_Deep_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Shift CL_Verify_InferLemmas_1 CLT_Kernel_Level CLT3_Kernel_Core
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_TypeChecker_1 CL3_Verify_InferLeaves_1
  CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5
  CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_InferIOLeaves_1 CL3_Verify_InferIOLeaves_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ioNeutral_shiftFrom  Verify_Deep.lean:478 *)
Theorem CL_ioNeutral_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_ioNeutral (CL_Expr_shiftFrom p e) <=> CL_Expr_ioNeutral e
Proof
  rpt gen_tac >> simp [CL_Expr_ioNeutral_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.isForallE_shiftFrom  Verify_Deep.lean:488 *)
Theorem CL_isForallE_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isForallE (CL_Expr_shiftFrom p e) <=> CL_Expr_isForallE e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_isForallE_def, CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp [CL_Expr_isForallE_def]
QED

(* Lean: ConLeche.iotaCertsFull_shift  Verify_Deep.lean:494 *)
Theorem CL_iotaCertsFull_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(args:CL_Expr list) (ty:CL_Expr).
          CL_Expr_WScoped d ty ==>
          (!(x:CL_Expr). MEM x args ==> CL_Expr_WScoped d x) ==>
          CL_iotaCertsFull_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p ty)
            (MAP (CL_Expr_shiftFrom p) args) =
            CL_iotaCertsFull_CheckM (CL_pureFns mode eager env fuel) env d ty args))
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_ShiftClaims_def, CL_InferShift_def, CL_DefEqShift_def] >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `args` >- simp [CL_iotaCertsFull_CheckM_def] >>
  Cases_on `ty` >>
  simp [CL_Expr_shiftFrom_def, CL_iotaCertsFull_CheckM_def,
        CL_Expr_WScoped_def, GSYM CL_inferTypeCore_def, GSYM CL_isDefEqCore_def] >-
    (IF_CASES_TAC >> simp [CL_iotaCertsFull_CheckM_def]) >>
  rpt strip_tac >>
  simp [GSYM CL_Expr_shiftFrom_instantiate1_gen] >>
  rename1 `CL_inferTypeCore mode eager env fuel d arg` >>
  Cases_on `CL_inferTypeCore mode eager env fuel d arg` >>
  fs [CL_Except_map_def, CL_Except_bind_simps] >>
  rename1 `CL_inferTypeCore mode eager env fuel d arg = CL_Except_ok ta` >>
  `CL_Expr_WScoped d ta` by metis_tac [CL_inferTypeCore_WScoped] >>
  simp [] >>
  first_x_assum (fn th => TRY (simp [th])) >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.etaProjs_shift  Verify_Deep.lean:545 *)
Theorem CL_etaProjs_shift:
  !(p:num) (TT:CL_Name) (b:CL_Expr) (nF:num).
    CL_etaProjs TT (CL_Expr_shiftFrom p b) nF = MAP (CL_Expr_shiftFrom p) (CL_etaProjs TT b nF)
Proof
  simp [CL_etaProjs_def, MAP_MAP_o, o_DEF, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.etaFabArgsE_shift  Verify_Deep.lean:554 *)
Theorem CL_etaFabArgsE_shift:
  !(p:num) (TT:CL_Name) (targs:CL_Expr list) (major:CL_Expr) (nF:num).
    CL_etaFabArgsE TT (MAP (CL_Expr_shiftFrom p) targs) (CL_Expr_shiftFrom p major) nF =
      MAP (CL_Expr_shiftFrom p) (CL_etaFabArgsE TT targs major nF)
Proof
  simp [CL_etaFabArgsE_def, MAP_APPEND, CL_etaProjs_shift]
QED

(* Lean: ConLeche.defEqList_shift  Verify_Deep.lean:561 *)
Theorem CL_defEqList_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(ass:CL_Expr list) (bs:CL_Expr list).
          (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped d x) ==>
          (!(x:CL_Expr). MEM x bs ==> CL_Expr_WScoped d x) ==>
          CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (MAP (CL_Expr_shiftFrom p) ass)
            (MAP (CL_Expr_shiftFrom p) bs) =
            CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env d ass bs))
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_ShiftClaims_def, CL_DefEqShift_def] >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_defEqList_CheckM_def, GSYM CL_isDefEqCore_def,
        DISJ_IMP_THM, FORALL_AND_THM] >>
  strip_tac >> strip_tac >> simp []
QED

(* Lean: ConLeche.defeqSpine_shift  Verify_Deep.lean:592 *)
Theorem CL_defeqSpine_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_defeqSpine_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_defeqSpine_CheckM (CL_pureFns mode eager env fuel) env d a b))
Proof
  rpt strip_tac >>
  `CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env (d + 1)
     (MAP (CL_Expr_shiftFrom p) (REVERSE (CL_Expr_getAppArgs a)))
     (MAP (CL_Expr_shiftFrom p) (REVERSE (CL_Expr_getAppArgs b))) =
   CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env d
     (REVERSE (CL_Expr_getAppArgs a)) (REVERSE (CL_Expr_getAppArgs b))`
    by (irule CL_defEqList_shift >> simp [] >>
        metis_tac [CL_Expr_WScoped_getAppArgs]) >>
  simp [CL_defeqSpine_CheckM_def, CL_Expr_getAppFn_shiftFrom,
        CL_Expr_getAppArgs_shiftFrom, GSYM MAP_REVERSE] >>
  Cases_on `CL_Expr_getAppFn a` >> simp [CL_Expr_shiftFrom_def] >-
    (IF_CASES_TAC >> simp []) >>
  Cases_on `CL_Expr_getAppFn b` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

Theorem deep_inferIO_shift_bind[local]:
  !mode eager env fuel p d e f g.
    CL_EnvWF env /\ CL_InferIOShift mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d e /\
    (!t. CL_Expr_WScoped d t ==> f (CL_Expr_shiftFrom p t) = g t) ==>
    CL_Except_bind
      (CL_inferTypeIO mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e)) f =
    CL_Except_bind (CL_inferTypeIO mode eager env fuel d e) g
Proof
  simp [CL_InferIOShift_def] >> rpt strip_tac >> simp [] >>
  Cases_on `CL_inferTypeIO mode eager env fuel d e` >>
  fs [CL_Except_map_def, CL_Except_bind_simps] >>
  metis_tac [CL_inferTypeIO_WScoped]
QED

Theorem deep_inferIO_whnf_shift_bind[local]:
  !mode eager env fuel p d e f g.
    CL_EnvWF env /\ CL_InferIOShift mode eager env fuel /\
    CL_WhnfShift mode eager env fuel /\ p <= d /\ CL_Expr_WScoped d e /\
    (!w. f (CL_Expr_shiftFrom p w) = g w) ==>
    CL_Except_bind
      (CL_inferTypeIO mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e))
      (\ta. CL_Except_bind (CL_inferTypeIO mode eager env fuel (d + 1) ta)
        (\r1. CL_Except_bind (CL_whnf mode eager env fuel (d + 1) r1) f)) =
    CL_Except_bind (CL_inferTypeIO mode eager env fuel d e)
      (\ta. CL_Except_bind (CL_inferTypeIO mode eager env fuel d ta)
        (\r1. CL_Except_bind (CL_whnf mode eager env fuel d r1) g))
Proof
  simp [CL_WhnfShift_def] >> rpt strip_tac >>
  irule deep_inferIO_shift_bind >> simp [] >> rpt strip_tac >>
  irule deep_inferIO_shift_bind >> simp [] >> rpt strip_tac >>
  simp [] >> rename1 `CL_whnf mode eager env fuel d et` >>
  Cases_on `CL_whnf mode eager env fuel d et` >>
  fs [CL_Except_map_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.proofIrrel_shift  Verify_Deep.lean:626 *)
Theorem CL_proofIrrel_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Expr_WScoped d a ==>
          CL_Expr_WScoped d b ==>
          CL_proofIrrel_CheckM (CL_pureFns mode eager env fuel) (d + 1) (CL_Expr_shiftFrom p a)
            (CL_Expr_shiftFrom p b) =
            CL_proofIrrel_CheckM (CL_pureFns mode eager env fuel) d a b))
Proof
  rpt gen_tac >> disch_tac >> simp [CL_ShiftClaims_def] >>
  rpt strip_tac >>
  simp [CL_proofIrrel_CheckM_def, GSYM CL_inferTypeIO_def, GSYM CL_whnf_def] >>
  irule deep_inferIO_whnf_shift_bind >> simp [] >> gen_tac >>
  Cases_on `w` >> simp [CL_Expr_shiftFrom_def] >-
    (IF_CASES_TAC >> simp []) >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  irule deep_inferIO_whnf_shift_bind >> simp [] >> gen_tac >>
  Cases_on `w` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED
