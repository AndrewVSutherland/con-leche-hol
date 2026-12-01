Theory CL3_Verify_InferLemmas_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_CoreDefs_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structEtaFull_inv  Verify_InferLemmas.lean:1770 *)
Theorem CL_structEtaFull_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_structEtaFullFueled mode eager env fuel d a b = CL_Except_ok T ==>
    (?(tb:CL_Expr) (wtb:CL_Expr).
       CL_inferTypeIO mode eager env fuel d b = CL_Except_ok tb /\
       CL_whnf mode eager env fuel d tb = CL_Except_ok wtb /\
       CL_structEtaCertWithFueled mode eager env fuel d a b wtb = CL_Except_ok T)
Proof
  rpt gen_tac >>
  simp [CL_structEtaFullFueled_def, CL_structEtaFull_CheckM_def,
        CL3_Kernel_TypeChecker_1Theory.CL_inferTypeIO_def,
        CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_structEtaCertWithFueled_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.structEtaExpand_succ_inv  Verify_InferLemmas.lean:1796 *)
Theorem CL_structEtaExpand_succ_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
    CL_structEtaExpandFueled mode eager env fuel (k + 1) d a b t = CL_Except_ok T ==>
    (?(dom:CL_Expr) (body:CL_Expr).
       t = CL_Expr_forallE dom body /\
       CL_structEtaExpandFueled mode eager env fuel k (d + 1) (CL_Expr_app a (CL_Expr_fvar d dom))
         (CL_Expr_app b (CL_Expr_fvar d dom))
         (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) =
         CL_Except_ok T)
Proof
  rpt gen_tac >> Cases_on ‘t’ >>
  simp [GSYM ADD1, CL_structEtaExpandFueled_def, Once CL_structEtaExpand_CheckM_def]
QED

(* Lean: ConLeche.ioNeutral_of_etaCtorPartial  Verify_InferLemmas.lean:1808 *)
Theorem CL_ioNeutral_of_etaCtorPartial:
  !(env:CL_Env) (a:CL_Expr) (k:num). CL_etaCtorPartial env a = SOME k ==> CL_Expr_ioNeutral a
Proof
  rpt gen_tac >> simp [CL_etaCtorPartial_def, CL_Expr_ioNeutral_def] >>
  Cases_on ‘CL_Expr_getAppFn a’ >> simp []
QED

(* Lean: ConLeche.structEtaCert_inv  Verify_InferLemmas.lean:1816 *)
Theorem CL_structEtaCert_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_structEtaCertFueled mode eager env fuel d a b = CL_Except_ok T ==>
    CL_structEtaFullFueled mode eager env fuel d a b = CL_Except_ok T \/
    (?(k:num) (ta:CL_Expr) (tb:CL_Expr).
       CL_Expr_ioNeutral a /\
       CL_Expr_ioNeutral b /\
       CL_inferTypeIO mode eager env fuel d a = CL_Except_ok ta /\
       CL_inferTypeIO mode eager env fuel d b = CL_Except_ok tb /\
       CL_isDefEqCore mode eager env fuel d tb ta = CL_Except_ok T /\
       CL_structEtaExpandFueled mode eager env fuel k d a b ta = CL_Except_ok T)
Proof
  rpt gen_tac >> simp [CL_structEtaCertFueled_def, CL_structEtaCert_CheckM_def,
    CL_structEtaFullFueled_def, CL_structEtaExpandFueled_def,
    CL3_Kernel_TypeChecker_1Theory.CL_inferTypeIO_def, CL_isDefEqCore_def] >>
  IF_CASES_TAC >> simp [] >>
  Cases_on ‘CL_etaCtorPartial env a’ >> simp [] >>
  Cases_on ‘CL_Expr_ioNeutral b’ >> simp [CL_Except_bind_ok] >>
  strip_tac >> gvs [] >>
  BasicProvers.every_case_tac >> gvs [] >> metis_tac [CL_ioNeutral_of_etaCtorPartial]
QED

(* Lean: ConLeche.isPropType_inv  Verify_InferLemmas.lean:1863 *)
Theorem CL_isPropType_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (TT:CL_Expr).
    CL_isPropTypeFueled mode eager env fuel d TT = CL_Except_ok T ==>
    (?(tt:CL_Expr) (u:CL_Level).
       CL_inferTypeIO mode eager env fuel d TT = CL_Except_ok tt /\
       CL_whnf mode eager env fuel d tt = CL_Except_ok (CL_Expr_sort u) /\
       CL_Level_isEquiv u CL_Level_zero = SOME T)
Proof
  rpt gen_tac >> simp [CL_isPropTypeFueled_def, CL_isPropType_CheckM_def,
    CL3_Kernel_TypeChecker_1Theory.CL_inferTypeIO_def,
    CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_Except_bind_ok] >>
  strip_tac >> BasicProvers.every_case_tac >> gvs [] >>
  rename [‘CL_Level_isEquiv u CL_Level_zero = SOME T’] >>
  Cases_on ‘CL_Level_isEquiv u CL_Level_zero’ >> gvs [CL_liftFueled_CheckM_def]
QED

(* Lean: ConLeche.unitLikeFields_succ_inv  Verify_InferLemmas.lean:1892 *)
Theorem CL_unitLikeFields_succ_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (n:num) (d:num) (t:CL_Expr) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
    CL_unitLikeFields_CheckM (CL_pureFns mode eager env fuel) ul (n + 1) d t = CL_Except_ok T ==>
    (?(dom:CL_Expr) (body:CL_Expr).
       t = CL_Expr_forallE dom body /\
       (CL_isPropTypeFueled mode eager env fuel d dom = CL_Except_ok T \/ ul d dom = CL_Except_ok T) /\
       CL_unitLikeFields_CheckM (CL_pureFns mode eager env fuel) ul n (d + 1)
         (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) =
         CL_Except_ok T)
Proof
  rpt gen_tac >> Cases_on ‘t’ >>
  simp [GSYM ADD1, Once CL_unitLikeFields_CheckM_def, CL_isPropTypeFueled_def,
        CL_Except_bind_ok] >>
  strip_tac >> BasicProvers.every_case_tac >> gvs [CL_Except_bind_ok] >>
  BasicProvers.every_case_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.unitLikeStruct_inv  Verify_InferLemmas.lean:1924 *)
Theorem CL_unitLikeStruct_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (w:CL_Expr) (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
    CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel) ul env d w = CL_Except_ok T ==>
    (?(tele:CL_Expr) (n:num).
       CL_unitLikeShape env w = SOME (tele, n) /\
       CL_unitLikeFields_CheckM (CL_pureFns mode eager env fuel) ul n d tele = CL_Except_ok T)
Proof
  rpt gen_tac >> simp [CL_unitLikeStruct_CheckM_def] >>
  Cases_on ‘CL_unitLikeShape env w’ >> simp [] >> PairCases_on ‘x’ >> simp []
QED

(* Lean: ConLeche.unitLikeLoop_succ_inv  Verify_InferLemmas.lean:1937 *)
Theorem CL_unitLikeLoop_succ_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (f:num) (d:num) (TT:CL_Expr).
    CL_unitLikeLoopFueled mode eager env fuel (f + 1) d TT = CL_Except_ok T ==>
    (?(w:CL_Expr).
       CL_whnf mode eager env fuel d TT = CL_Except_ok w /\
       ((?(dom:CL_Expr) (body:CL_Expr).
           w = CL_Expr_forallE dom body /\
           CL_unitLikeLoopFueled mode eager env fuel f (d + 1)
             (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) =
             CL_Except_ok T) \/
        CL_unitLikeStruct_CheckM (CL_pureFns mode eager env fuel)
          (CL_unitLikeLoopFueled mode eager env fuel f)
          env
          d
          w =
          CL_Except_ok T))
Proof
  rpt gen_tac >> simp [GSYM ADD1, CL_unitLikeLoopFueled_def,
      Once CL_unitLikeLoop_CheckM_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def,
      CL_Except_bind_ok] >>
  strip_tac >> BasicProvers.every_case_tac >> gvs [] >> metis_tac []
QED
