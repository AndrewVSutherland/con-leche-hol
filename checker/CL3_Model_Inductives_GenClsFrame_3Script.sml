Theory CL3_Model_Inductives_GenClsFrame_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Prelude CLT3_Prelude CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1 CL3_Verify_Mono_1 CL3_Verify_Mono_2
  CL3_Verify_Mono_3 CL3_Kernel_TypeChecker_1 CL3_Verify_ExceptBind_1 CL3_Verify_BinderLoop_1
  CL3_Verify_BinderLoop_2 CL3_Verify_BinderLoop_3 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem oEL_append_cut[local]:
  !l l' n. oEL n (l ++ l') =
    if n < LENGTH l then oEL n l else oEL (n - LENGTH l) l'
Proof
  Induct >> simp [oEL_def] >> rpt gen_tac >> Cases_on `n` >> simp [oEL_def] >>
  `((SUC n' < LENGTH l + 1 /\ 0 < LENGTH l) <=> n' < LENGTH l)` by decide_tac >>
  `SUC n' - (LENGTH l + 1) = n' - LENGTH l` by decide_tac >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.list_getD_append_left  Model_Inductives_GenClsFrame.lean:168 *)
Theorem CL_Model_list_getD_append_left:
  !(l:'alpha list) (l':'alpha list) (d:'alpha) (n:num).
    n < LENGTH l ==> CL_List_getD (l ++ l') n d = CL_List_getD l n d
Proof
  simp [CL_List_getD_def, oEL_append_cut]
QED

(* Lean: ConLeche.Model.list_getD_append_right  Model_Inductives_GenClsFrame.lean:172 *)
Theorem CL_Model_list_getD_append_right:
  !(l:'alpha list) (l':'alpha list) (d:'alpha) (n:num).
    LENGTH l <= n ==> CL_List_getD (l ++ l') n d = CL_List_getD l' (n - LENGTH l) d
Proof
  simp [CL_List_getD_def, oEL_append_cut, NOT_LESS]
QED

(* Lean: ConLeche.Model.inferTypeCore_forallE_dom_sort  Model_Inductives_GenClsFrame.lean:176 *)
Theorem CL_Model_inferTypeCore_forallE_dom_sort:
  !(envK:CL_Env) (FF:num) (d:num) (ty:CL_Expr) (bd:CL_Expr) (s:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F envK FF d (CL_Expr_forallE ty bd) = CL_Except_ok s ==>
    (?(tty:CL_Expr) (u:CL_Level).
       CL_inferTypeCore CL_CheckMode_verified F envK FF d ty = CL_Except_ok tty /\
       CL_whnf CL_CheckMode_verified F envK FF d tty = CL_Except_ok (CL_Expr_sort u))
Proof
  rpt gen_tac >> Cases_on `FF` >> simp [CL_inferTypeCore_zero] >>
  simp [ADD1, CL_inferTypeCore_forallE_eq, Once CL_Except_bind_ok] >>
  strip_tac >>
  qpat_x_assum `CL_Except_bind _ _ = CL_Except_ok _` mp_tac >>
  simp [Once CL_Except_bind_ok] >> strip_tac >>
  qpat_x_assum `CL_whnf _ _ _ _ _ _ = CL_Except_ok _`
    (fn th => ASSUME_TAC th >>
      Cases_on [ANTIQUOTE (rand (rhs (concl th)))]) >>
  fs [] >>
  `n <= n + 1` by decide_tac >>
  metis_tac [CL_inferTypeCore_mono, CL_whnf_mono]
QED

Theorem openPis_head[local]:
  !k e d xs out. CL_openPisAtFvars (SUC k) e d = SOME (xs,out) ==>
  ?dom bd rest. e = CL_Expr_forallE dom bd /\ xs = CL_Expr_fvar d dom :: rest
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

Theorem openPis_inferred_residual[local]:
  !i envK FF d e s xs out.
    CL_openPisAtFvars i e d = SOME (xs,out) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok s ==>
    ?bt. CL_inferTypeCore CL_CheckMode_verified F envK FF (d + i) out = CL_Except_ok bt
Proof
  Cases >> simp [CL_openPisAtFvars_def] >>
  simp [ADD1] >> metis_tac [CL_Model_inferTypeCore_openPis_body]
QED

(* Lean: ConLeche.Model.inferTypeCore_openPis_dom_sort  Model_Inductives_GenClsFrame.lean:195 *)
Theorem CL_Model_inferTypeCore_openPis_dom_sort:
  !(envK:CL_Env) (FF:num) (n:num) (d:num) (e:CL_Expr) (s:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok s ==>
    (!(i:num) (x:CL_Expr).
       oEL i fvs = SOME x ==>
       (?(t:CL_Expr) (u:CL_Level).
          CL_inferTypeCore CL_CheckMode_verified F envK FF (d + i) (CL_Expr_fvarTypeD x) = CL_Except_ok t /\
          CL_whnf CL_CheckMode_verified F envK FF (d + i) t = CL_Except_ok (CL_Expr_sort u)))
Proof
  rpt strip_tac >>
  `LENGTH fvs = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `i < n` by fs [oEL_EQ_EL] >>
  `i + (n - i) = n` by decide_tac >>
  qspecl_then [`i`, `n - i`, `e`, `d`, `fvs`, `oo`] mp_tac
    CL_Model_openPisAtFvars_split >>
  asm_rewrite_tac [] >> strip_tac >>
  `LENGTH fvs' = i` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `?k. n - i = SUC k` by (qexists_tac `n - i - 1` >> decide_tac) >>
  qpat_x_assum `CL_openPisAtFvars (n - i) _ _ = SOME _` mp_tac >>
  simp [ASSUME ``n - i = SUC k``] >>
  disch_then (strip_assume_tac o MATCH_MP openPis_head) >>
  `x = CL_Expr_fvar (d + i) dom` by fs [oEL_append_cut, oEL_def] >>
  `?bt. CL_inferTypeCore CL_CheckMode_verified F envK FF (d + i)
          (CL_Expr_forallE dom bd) = CL_Except_ok bt`
    by metis_tac [openPis_inferred_residual] >>
  qpat_x_assum `x = CL_Expr_fvar _ _` SUBST_ALL_TAC >>
  simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def] >>
  qpat_x_assum `CL_inferTypeCore _ _ _ _ _ (CL_Expr_forallE _ _) = CL_Except_ok _`
    (ACCEPT_TAC o MATCH_MP CL_Model_inferTypeCore_forallE_dom_sort)
QED
