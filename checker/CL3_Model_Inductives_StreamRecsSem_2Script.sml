Theory CL3_Model_Inductives_StreamRecsSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env
  CLT_Kernel_ExprOps CL_Verify_Subst_1 CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT_Kernel_Inductives_IotaEq
  CL3_Verify_Inductives_ClassGenSyntax_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3
  CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Kernel_TypeChecker_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Verify_Rules_InferBridge_1
  CL3_Verify_Denote_TeleOpen_1 CL3_Model_Inductives_StreamRecsSem_1
Libs intLib wordsLib Omega

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem storedMotive_level_inv[local]:
  CL_motiveLevelQ pre m body = SOME u ==>
  ?k. CL_Expr_getAppFn body = CL_Expr_bvar k /\
      m + 1 <= k /\ k < m + 1 + LENGTH pre /\
      CL_Expr_piResult
        (CL_List_getD pre (LENGTH pre - 1 - (k - (m + 1)))
          CL_instInhabitedExpr) = CL_Expr_sort u
Proof
  simp [CL_motiveLevelQ_def] >> Cases_on `CL_Expr_getAppFn body` >>
  simp [AllCaseEqs ()]
QED

Theorem storedMotive_getD_append[local]:
  i < LENGTH xs ==> CL_List_getD (xs ++ ys) i v = CL_List_getD xs i v
Proof
  strip_tac >> `i < LENGTH (xs ++ ys)` by simp [] >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

Theorem storedMotive_indices[local]:
  (r:num) <= n /\ n - r + 1 <= k /\ k < n - r + 1 + r ==>
  k <= n /\ n - k < r /\ r - 1 - (k - (n - r + 1)) = n - k
Proof
  qabbrev_tac `m = n - r` >> strip_tac >>
  `m + r = n` by simp [Abbr `m`, SUB_ADD] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  `k <= n` by Omega.OMEGA_TAC >>
  `n - k < r` by Omega.OMEGA_TAC >>
  simp [SUB_RIGHT_SUB, SUB_LEFT_SUB] >> Omega.OMEGA_TAC
QED

(* Lean: ConLeche.Model.storedMotive_sort  Model_Inductives_StreamRecsSem.lean:292 *)
Theorem CL_Model_storedMotive_sort:
  !(envK:CL_Env) (FF:num) (SS:CL_Expr) (st:CL_Expr) (n:num) (rP:num) (fvs:CL_Expr list) (oo:CL_Expr) (pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
    CL_inferTypeCore CL_CheckMode_verified F envK FF 0 SS = CL_Except_ok st ==>
    CL_openPisAtFvars (n + 1) SS 0 = SOME (fvs, oo) ==>
    rP <= n ==>
    CL_Expr_stripPis rP SS = SOME (pre, rest) ==>
    CL_Expr_stripPis (n - rP + 1) rest = SOME (idx, body) ==>
    CL_motiveLevelQ pre (n - rP) body = SOME u ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF (n + 1) oo = CL_Except_ok (CL_Expr_sort u) /\
    CL_ensureSortCore CL_CheckMode_verified F envK FF (n + 1) (CL_Expr_sort u) = CL_Except_ok u
Proof
  rpt gen_tac >> rpt disch_tac >>
  `rP + (n - rP + 1) = n + 1` by Omega.OMEGA_TAC >>
  `CL_Expr_stripPis (n + 1) SS = SOME (pre ++ idx, body)` by
    (qspecl_then [`rP`, `SS`, `rest`, `pre`] mp_tac CL_stripPis_append >>
     asm_rewrite_tac [] >> disch_then (qspecl_then [`n - rP + 1`, `idx`, `body`] mp_tac) >>
     asm_rewrite_tac []) >>
  `LENGTH pre = rP` by metis_tac [CL_Expr_stripPis_length] >>
  drule_then strip_assume_tac storedMotive_level_inv >>
  `k <= n /\ n - k < LENGTH pre /\
   LENGTH pre - 1 - (k - (n - rP + 1)) = n - k` by
    (metis_tac [storedMotive_indices]) >>
  `CL_List_getD (pre ++ idx) (n - k) CL_instInhabitedExpr =
   CL_List_getD pre (n - k) CL_instInhabitedExpr` by
    (irule storedMotive_getD_append >> asm_rewrite_tac []) >>
  `CL_Expr_piResult (CL_List_getD (pre ++ idx) (n - k) CL_instInhabitedExpr) =
     CL_Expr_sort u` by metis_tac [] >>
  drule_then strip_assume_tac CL_Model_endsInSort_of_piResult >>
  `n - k < n + 1` by (POP_ASSUM_LIST (K ALL_TAC) >> Omega.OMEGA_TAC) >>
  `?ty. oEL (n - k) fvs = SOME (CL_Expr_fvar (n - k) ty) /\ CL_EndsInSort j u ty` by
    (qspecl_then [`u`,`j`,`n + 1`,`SS`,`0`,`fvs`,`oo`,`pre ++ idx`,`body`]
       mp_tac CL_Model_openPis_dom_endsInSort >> asm_rewrite_tac [] >>
     disch_then (qspec_then `n - k` mp_tac) >> asm_rewrite_tac [] >> simp []) >>
  `LENGTH fvs = n + 1` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `!a. MEM a fvs ==> CL_Expr_looseBVarsBounded 0 a` by
    (gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `i < LENGTH fvs` >>
     `oEL i fvs = SOME a` by (irule (iffRL (SPEC_ALL oEL_EQ_EL)) >> metis_tac []) >>
     qspecl_then [`n + 1`,`SS`,`0`,`fvs`,`oo`] mp_tac CL_openPisAtFvars_index >>
     asm_rewrite_tac [] >> disch_then (qspecl_then [`i`,`a`] mp_tac) >>
     asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac [CL_Expr_looseBVarsBounded_def]) >>
  `CL_Expr_instSeq fvs n (CL_Expr_bvar k) = CL_Expr_fvar (n - k) ty` by
    (`n - k < LENGTH fvs` by asm_rewrite_tac [] >>
     drule_all CL_Expr_instSeq_bvar >> simp []) >>
  drule_all CL_Model_inferTypeCore_openPis_body >>
  simp [] >> disch_then strip_assume_tac >>
  `oo = CL_Expr_instSeq fvs n body` by
    (drule_all CL_Verify_openPisAtFvars_instSeq >> simp []) >>
  `oo = CL_Expr_mkAppN (CL_Expr_fvar (n - k) ty)
      (MAP (CL_Expr_instSeq fvs n) (CL_Expr_getAppArgs body))` by
    (qpat_x_assum `oo = CL_Expr_instSeq _ _ body` (fn ho =>
       qspecl_then [`fvs`,`n`,`CL_Expr_getAppFn body`,`CL_Expr_getAppArgs body`]
         (mp_tac o TRANS ho o REWRITE_RULE [CL_Expr_mkAppN_getApp])
         CL_Expr_instSeq_mkAppN) >>
     asm_rewrite_tac [ETA_THM]) >>
  qpat_x_assum `oo = CL_Expr_mkAppN _ _` SUBST_ALL_TAC >>
  qabbrev_tac `args = MAP (CL_Expr_instSeq fvs n) (CL_Expr_getAppArgs body)` >>
  qpat_assum `CL_inferTypeCore _ _ _ _ _ (CL_Expr_mkAppN _ _) = _`
    (strip_assume_tac o MATCH_MP CL_Model_inferTypeCore_mkAppN_fn_inv) >>
  `1 <= FF` by metis_tac [CL_Model_inferTypeCore_pos] >>
  `FF = (FF - 1) + 1` by simp [SUB_ADD] >>
  `tf = ty` by
    (qpat_x_assum `CL_inferTypeCore _ _ _ FF _ (CL_Expr_fvar _ _) = _` mp_tac >>
     qpat_x_assum `FF = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     metis_tac [CL_Rules_inferTypeCore_fvar_inv]) >>
  qpat_x_assum `FF = (FF - 1) + 1` kall_tac >>
  qpat_x_assum `tf = ty` SUBST_ALL_TAC >>
  drule_then assume_tac CL_ensureSortCore_inv >>
  `LENGTH args = j` by
    (qspecl_then [`envK`,`FF`,`n + 1`,`u`,`args`,`CL_Expr_fvar (n - k) ty`,
                  `ty`,`bt`,`j`,`u'`] mp_tac CL_Model_inferTypeCore_mkAppN_endsInSort_len >>
     asm_rewrite_tac []) >>
  `?bs. CL_Expr_stripPis (LENGTH args) ty = SOME (bs, CL_Expr_sort u)` by
    (qpat_x_assum `CL_EndsInSort j u ty` (mp_tac o MATCH_MP CL_EndsInSort_stripPis) >>
     asm_rewrite_tac []) >>
  `bt = CL_Expr_sort u` by
    (qspecl_then [`CL_CheckMode_verified`,`envK`,`FF`,`n + 1`,`args`,
                  `CL_Expr_fvar (n - k) ty`,`ty`,`bs`,`u`,`bt`]
       mp_tac CL_Model_inferTypeCore_mkAppN_sort >> asm_rewrite_tac []) >>
  qpat_x_assum `bt = CL_Expr_sort u` SUBST_ALL_TAC >>
  drule_then (SUBST_ALL_TAC o SYM) CL_Model_ensureSortCore_sort_eq >>
  conj_tac >> first_assum ACCEPT_TAC
QED
