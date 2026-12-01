Theory CL3_Model_Inductives_StructFrameKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Name
  CL_Verify_Subst_1 CLT_Kernel_CoreDefs CLT_Kernel_Level CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
  CL3_Kernel_TypeChecker_1 CL3_Verify_BinderLoop_1 CL3_Verify_BinderLoop_2 CL3_Verify_BinderLoop_3
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Inductives_ClassGenSyntax_1 CL3_Verify_ExceptBind_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.whnf_sort_eq  Model_Inductives_StructFrameKit.lean:57 *)
Theorem CL_Model_whnf_sort_eq:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (u:CL_Level) (e':CL_Expr).
    CL_whnf mode F env FF d (CL_Expr_sort u) = CL_Except_ok e' ==> e' = CL_Expr_sort u
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`mode`, `F`, `env`, `FF`, `FF + 2`] CL_whnf_mono) >>
  impl_tac >- decide_tac >>
  disch_then (qspecl_then [`d`, `CL_Expr_sort u`, `e'`] mp_tac) >>
  fs [CL_whnf_sort]
QED

(* Lean: ConLeche.Model.ensureSortCore_sort_eq  Model_Inductives_StructFrameKit.lean:63 *)
Theorem CL_Model_ensureSortCore_sort_eq:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (u:CL_Level) (v:CL_Level).
    CL_ensureSortCore mode F env FF d (CL_Expr_sort u) = CL_Except_ok v ==> v = u
Proof
  rpt strip_tac >> drule CL_ensureSortCore_inv >>
  disch_then (mp_tac o MATCH_MP CL_Model_whnf_sort_eq) >> simp []
QED

(* Lean: ConLeche.Model.inferTypeCore_sort_inv  Model_Inductives_StructFrameKit.lean:67 *)
Theorem CL_Model_inferTypeCore_sort_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (u:CL_Level) (t:CL_Expr).
    CL_inferTypeCore mode F env FF d (CL_Expr_sort u) = CL_Except_ok t ==>
    t = CL_Expr_sort (CL_Level_succ u)
Proof
  rpt gen_tac >> Cases_on `FF` >>
  simp [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Model.inferTypeCore_mkAppN_fn_inv  Model_Inductives_StructFrameKit.lean:77 *)
Theorem CL_Model_inferTypeCore_mkAppN_fn_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (ass:CL_Expr list) (f:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode F env FF d (CL_Expr_mkAppN f ass) = CL_Except_ok t ==>
    (?(tf:CL_Expr). CL_inferTypeCore mode F env FF d f = CL_Except_ok tf)
Proof
  ntac 4 gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  drule_then strip_assume_tac CL_inferTypeCore_app_inv' >> metis_tac []
QED

Theorem sfk_app_pi[local]:
  CL_inferTypeCore mode F env FF d f = CL_Except_ok (CL_Expr_forallE dom body) ==>
  CL_inferTypeCore mode F env FF d (CL_Expr_app f a) = CL_Except_ok r ==>
  r = CL_Expr_instantiate1 body a 0
Proof
  rpt strip_tac >> drule_then strip_assume_tac CL_inferTypeCore_app_inv' >>
  gvs [] >> drule CL_whnf_forallE_eq >> simp []
QED

Theorem sfk_strip_inst[local]:
  CL_Expr_stripPis n body = SOME (bs, CL_Expr_sort s) ==>
  ?cs. CL_Expr_stripPis n (CL_Expr_instantiate1 body a 0) = SOME (cs, CL_Expr_sort s)
Proof
  strip_tac >>
  `IS_SOME (CL_Expr_stripPis n (CL_Expr_instantiate1 body a 0))` by
    (irule CL_Expr_stripPis_instantiate1_isSome >> fs []) >>
  fs [IS_SOME_EXISTS, pairTheory.EXISTS_PROD] >>
  drule_all CL_Expr_stripPis_instantiate1_eq >>
  fs [CL_Expr_instantiate1_sort] >> metis_tac []
QED

Theorem sfk_strip_suc[local]:
  CL_Expr_stripPis (SUC n) e = SOME (bs, CL_Expr_sort s) ==>
  ?dom body cs. e = CL_Expr_forallE dom body /\
    CL_Expr_stripPis n body = SOME (cs, CL_Expr_sort s)
Proof
  Cases_on `e` >>
  simp [CL_Expr_stripPis_def, OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.inferTypeCore_mkAppN_sort  Model_Inductives_StructFrameKit.lean:88 *)
Theorem CL_Model_inferTypeCore_mkAppN_sort:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (ass:CL_Expr list) (f:CL_Expr) (ty:CL_Expr) (bs:CL_Expr list) (s:CL_Level) (t:CL_Expr).
    CL_inferTypeCore mode F env FF d f = CL_Except_ok ty ==>
    CL_Expr_stripPis (LENGTH ass) ty = SOME (bs, CL_Expr_sort s) ==>
    CL_inferTypeCore mode F env FF d (CL_Expr_mkAppN f ass) = CL_Except_ok t ==>
    t = CL_Expr_sort s
Proof
  ntac 4 gen_tac >> Induct_on `ass`
  >- simp [CL_Expr_mkAppN_def, CL_Expr_stripPis_def] >>
  simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >>
  drule_then strip_assume_tac sfk_strip_suc >> gvs [] >>
  drule_then strip_assume_tac CL_Model_inferTypeCore_mkAppN_fn_inv >>
  drule_all sfk_app_pi >> strip_tac >> gvs [] >>
  metis_tac [sfk_strip_inst]
QED

(* Lean: ConLeche.Model.inferTypeCore_mkAppN_endsInSort_len  Model_Inductives_StructFrameKit.lean:129 *)
Theorem CL_Model_inferTypeCore_mkAppN_endsInSort_len:
  !(envK:CL_Env) (FF:num) (d:num) (s:CL_Level) (ass:CL_Expr list) (f:CL_Expr) (TT:CL_Expr) (t:CL_Expr) (m:num) (u:CL_Level).
    CL_inferTypeCore CL_CheckMode_verified F envK FF d f = CL_Except_ok TT ==>
    CL_EndsInSort m s TT ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d (CL_Expr_mkAppN f ass) = CL_Except_ok t ==>
    CL_whnf CL_CheckMode_verified F envK FF d t = CL_Except_ok (CL_Expr_sort u) ==>
    LENGTH ass = m
Proof
  ntac 4 gen_tac >> Induct_on `ass` >>
  simp [CL_Expr_mkAppN_def] >-
    (rpt gen_tac >> Cases_on `m` >> simp [] >> Cases_on `TT` >>
     simp [CL_EndsInSort_def] >> rpt strip_tac >>
     gvs [] >>
     drule CL_whnf_forallE_eq >> simp []) >>
  rpt gen_tac >> Cases_on `m` >> simp [] >-
    (simp [CL_EndsInSort_def] >> rpt strip_tac >> gvs [] >>
     drule_then strip_assume_tac CL_Model_inferTypeCore_mkAppN_fn_inv >>
     drule_then strip_assume_tac CL_inferTypeCore_app_inv' >> gvs [] >>
     drule CL_Model_whnf_sort_eq >> simp []) >>
  Cases_on `TT` >> simp [CL_EndsInSort_def] >> rpt strip_tac >>
  drule_then strip_assume_tac CL_Model_inferTypeCore_mkAppN_fn_inv >>
  drule_all sfk_app_pi >> strip_tac >> gvs [] >>
  metis_tac [CL_EndsInSort_instantiate1']
QED

(* Lean: ConLeche.Model.inferTypeCore_pos  Model_Inductives_StructFrameKit.lean:168 *)
Theorem CL_Model_inferTypeCore_pos:
  !(envK:CL_Env) (d:num) (e:CL_Expr) (r:CL_Expr) (FF:num).
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok r ==> 1 <= FF
Proof
  rpt gen_tac >> Cases_on `FF` >> simp [CL_inferTypeCore_zero]
QED

(* Lean: ConLeche.Model.inferTypeCore_forallE_peel  Model_Inductives_StructFrameKit.lean:177 *)
Theorem CL_Model_inferTypeCore_forallE_peel:
  !(envK:CL_Env) (d:num) (FF:num) (ty:CL_Expr) (bd:CL_Expr) (s:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F envK FF d (CL_Expr_forallE ty bd) = CL_Except_ok s ==>
    (?(F0:num) (udom:CL_Level) (v:CL_Level) (bt1:CL_Expr).
       FF = F0 + 1 /\
       1 <= F0 /\
       CL_inferTypeCore CL_CheckMode_verified F envK F0 (d + 1)
         (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) =
         CL_Except_ok bt1 /\
       CL_ensureSortCore CL_CheckMode_verified F envK F0 (d + 1) bt1 = CL_Except_ok v /\
       s = CL_Expr_sort (CL_Level_imax udom v))
Proof
  rpt gen_tac >> Cases_on `FF` >> simp [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_forallE_eq, CL_Except_bind_ok] >>
  strip_tac >> rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs [CL_Except_bind_ok] >> metis_tac [CL_Model_inferTypeCore_pos]
QED

Theorem sfk_open_suc[local]:
  CL_openPisAtFvars (SUC n) e d = SOME (fvs, oo) ==>
  ?ty bd xs. e = CL_Expr_forallE ty bd /\
    CL_openPisAtFvars n (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) (d + 1) = SOME (xs, oo)
Proof
  Cases_on `e` >> simp [CL_openPisAtFvars_def] >>
  simp [AllCaseEqs(), pairTheory.EXISTS_PROD] >> metis_tac []
QED

Theorem sfk_fuel_lift[local]:
  CL_inferTypeCore CL_CheckMode_verified F env FF d oo = CL_Except_ok bt /\
  CL_ensureSortCore CL_CheckMode_verified F env FF d bt = CL_Except_ok u ==>
  ?bt u. CL_inferTypeCore CL_CheckMode_verified F env (SUC FF) d oo = CL_Except_ok bt /\
         CL_ensureSortCore CL_CheckMode_verified F env (SUC FF) d bt = CL_Except_ok u
Proof
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono, LESS_EQ_SUC_REFL]
QED

(* Lean: ConLeche.Model.inferTypeCore_openPis_body  Model_Inductives_StructFrameKit.lean:205 *)
Theorem CL_Model_inferTypeCore_openPis_body:
  !(envK:CL_Env) (n:num) (d:num) (FF:num) (e:CL_Expr) (s:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_openPisAtFvars (n + 1) e d = SOME (fvs, oo) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF d e = CL_Except_ok s ==>
    (?(bt:CL_Expr) (u:CL_Level).
       CL_inferTypeCore CL_CheckMode_verified F envK FF (d + (n + 1)) oo = CL_Except_ok bt /\
       CL_ensureSortCore CL_CheckMode_verified F envK FF (d + (n + 1)) bt = CL_Except_ok u)
Proof
  gen_tac >> Induct_on `n` >> rpt gen_tac >>
  strip_tac >> drule_then strip_assume_tac (REWRITE_RULE [ADD1] sfk_open_suc) >>
  gvs [CL_openPisAtFvars_def] >> strip_tac >>
  drule_then strip_assume_tac CL_Model_inferTypeCore_forallE_peel >>
  gvs [GSYM ADD1, ADD_CLAUSES]
  >- (irule sfk_fuel_lift >> metis_tac []) >>
  qpat_x_assum `!x y z a b c. _`
    (qspecl_then [`SUC d`, `F0`, `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0`,
                  `bt1`, `xs`, `oo`] mp_tac) >>
  fs [ADD_CLAUSES] >> strip_tac >>
  irule sfk_fuel_lift >> metis_tac []
QED

(* Lean: ConLeche.Model.eval_imax_eq_zero_iff  Model_Inductives_StructFrameKit.lean:242 *)
Theorem CL_Model_eval_imax_eq_zero_iff:
  !(phi:CL_Name -> num) (l:CL_Level) (r:CL_Level).
    CL_Level_eval phi (CL_Level_imax l r) = 0 <=> CL_Level_eval phi r = 0
Proof
  rw [CL_Level_eval_def] >> fs []
QED
