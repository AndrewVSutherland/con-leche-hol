Theory CL3_Model_Inductives_GenClsFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env CLT_Kernel_Env CL_Kernel_ExprOps_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_GenRecPins_1 CL3_Model_Inductives_GenRecPins_2 CL3_Model_Inductives_GenRecPins_3
  CL3_Model_Inductives_GenRecPins_4 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem oEL_at_append_boundary[local]:
  !xs ys. oEL (LENGTH xs) (xs ++ ys) = oEL 0 ys
Proof
  Induct >> simp [oEL_def]
QED

Theorem openPis_head[local]:
  !k e d fvs oo.
    CL_openPisAtFvars (SUC k) e d = SOME (fvs, oo) ==>
    ?dom bd tail. e = CL_Expr_forallE dom bd /\
                  fvs = CL_Expr_fvar d dom :: tail
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

Theorem infer_openPis_residual[local]:
  !i envK FF d e s fa mid.
    CL_openPisAtFvars i e d = SOME (fa, mid) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok s ==>
    ?bt. CL_inferTypeCore CL_CheckMode_verified F envK FF (d + i) mid =
         CL_Except_ok bt
Proof
  Cases >- (simp [CL_openPisAtFvars_def] >> metis_tac []) >>
  REWRITE_TAC [ADD1] >> rpt strip_tac >>
  drule CL_Model_inferTypeCore_openPis_body >>
  disch_then (drule_then strip_assume_tac) >>
  qexists_tac `bt` >> first_assum ACCEPT_TAC
QED

Theorem infer_openPis_head_dom[local]:
  !mid dom bd fb di tail x envK FF bt.
    mid = CL_Expr_forallE dom bd /\
    fb = CL_Expr_fvar di dom :: tail /\
    oEL 0 fb = SOME x /\
    CL_inferTypeCore CL_CheckMode_verified F envK FF di mid = CL_Except_ok bt ==>
    ?t. CL_inferTypeCore CL_CheckMode_verified F envK FF di
         (CL_Expr_fvarTypeD x) = CL_Except_ok t
Proof
  rpt strip_tac >> gvs [oEL_def] >>
  REWRITE_TAC [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
               CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def] >>
  drule_then ACCEPT_TAC CL_inferTypeCore_forallE_dom'
QED

(* Lean: ConLeche.Model.inferTypeCore_openPis_dom  Model_Inductives_GenClsFrame.lean:68 *)
Theorem CL_Model_inferTypeCore_openPis_dom:
  !(envK:CL_Env) (FF:num) (n:num) (d:num) (e:CL_Expr) (s:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok s ==>
    (!(i:num) (x:CL_Expr).
       oEL i fvs = SOME x ==>
       (?(t:CL_Expr).
          CL_inferTypeCore CL_CheckMode_verified F envK FF (d + i) (CL_Expr_fvarTypeD x) = CL_Except_ok t))
Proof
  rpt strip_tac >>
  `LENGTH fvs = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `i < n` by (qpat_x_assum `oEL _ _ = _` mp_tac >> simp [oEL_THM]) >>
  `i + (n - i) = n` by decide_tac >>
  qspecl_then [`i`, `n - i`, `e`, `d`, `fvs`, `oo`] mp_tac
    CL_Model_openPisAtFvars_split >>
  impl_tac >- metis_tac [] >>
  disch_then (qx_choosel_then [`fa`, `fb`, `mid`] strip_assume_tac) >>
  `LENGTH fa = i` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `oEL 0 fb = SOME x` by
    (qpat_x_assum `oEL _ _ = _` mp_tac >>
     qpat_x_assum `LENGTH fa = i` (fn th => REWRITE_TAC [GSYM th]) >>
     simp [oEL_at_append_boundary]) >>
  `?k. n - i = SUC k` by (qexists_tac `n - i - 1` >> decide_tac) >>
  `?dom bd tail. mid = CL_Expr_forallE dom bd /\
      fb = CL_Expr_fvar (d + i) dom :: tail` by
    (qpat_x_assum `CL_openPisAtFvars (n - i) _ _ = _` mp_tac >>
     simp [] >> strip_tac >> drule_then ACCEPT_TAC openPis_head) >>
  qpat_x_assum `CL_openPisAtFvars i e d = SOME (fa, mid)`
    (mp_tac o MATCH_MP infer_openPis_residual) >>
  disch_then (drule_then strip_assume_tac) >>
  drule_all_then ACCEPT_TAC infer_openPis_head_dom
QED
