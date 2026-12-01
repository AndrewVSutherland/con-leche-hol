Theory CL3_Model_Inductives_StructFrameKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env
  CLT_Kernel_Level CLT_Kernel_Env CL_Verify_Subst_1 CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Level CL3_Kernel_TypeChecker_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Model_Inductives_StructFrameKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piBits_of_infer  Model_Inductives_StructFrameKit.lean:249 *)
Theorem CL_Model_piBits_of_infer:
  !(env:CL_Env) (n:num) (FF:num) (d:num) (e:CL_Expr) (t:CL_Expr) (v0:CL_Level) (fvs:CL_Expr list) (opened:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, opened) ==>
    CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
    CL_ensureSortCore CL_CheckMode_verified F env FF d t = CL_Except_ok v0 ==>
    (?(F':num) (tb:CL_Expr) (vb:CL_Level).
       CL_inferTypeCore CL_CheckMode_verified F env F' (d + n) opened = CL_Except_ok tb /\
       CL_ensureSortCore CL_CheckMode_verified F env F' (d + n) tb = CL_Except_ok vb /\
       (!(phi:CL_Name -> num). CL_Level_eval phi v0 = 0 <=> CL_Level_eval phi vb = 0))
Proof
  gen_tac >> Induct >> simp [CL_openPisAtFvars_def] >-
    metis_tac [] >>
  rpt gen_tac >> Cases_on `e` >> fs [CL_openPisAtFvars_def, AllCaseEqs(), pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> gvs [] >>
  Cases_on `FF` >> fs [CL_inferTypeCore_zero, ADD1] >>
  drule_then strip_assume_tac CL_inferTypeCore_forall_inv >>
  gvs [] >> drule_then strip_assume_tac CL_Model_ensureSortCore_sort_eq >> gvs [] >>
  qpat_x_assum `!FF d e t v0 fvs opened. _` (drule_all_then strip_assume_tac) >>
  simp [CL_Model_eval_imax_eq_zero_iff]
  >> `d + (n + 1) = d + 1 + n` by decide_tac >>
  qexistsl_tac [`F'`, `tb`, `vb`] >> fs []
QED

(* Lean: ConLeche.Model.openPisAtFvars_add  Model_Inductives_StructFrameKit.lean:296 *)
Theorem CL_Model_openPisAtFvars_add:
  !(n:num) (m:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (fvs':CL_Expr list) (oo:CL_Expr) (o':CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    CL_openPisAtFvars m oo (d + n) = SOME (fvs', o') ==>
    CL_openPisAtFvars (n + m) e d = SOME (fvs ++ fvs', o')
Proof
  Induct >> simp [CL_openPisAtFvars_def] >>
  gen_tac >> Cases >> simp [CL_openPisAtFvars_def, ADD_CLAUSES] >>
  rpt gen_tac >>
  qpat_abbrev_tac `rec = CL_openPisAtFvars n _ _` >>
  Cases_on `rec` >> gvs [] >>
  PairCases_on `x` >> gvs [] >>
  rpt strip_tac >>
  first_x_assum (drule_then mp_tac) >>
  `d + 1 + n = SUC (d + n)` by decide_tac >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  disch_then (qspecl_then [`m`, `fvs'`, `o'`] mp_tac) >>
  gvs []
QED

(* Lean: ConLeche.Model.openPisAtFvars_of_stripPis_sort  Model_Inductives_StructFrameKit.lean:326 *)
Theorem CL_Model_openPisAtFvars_of_stripPis_sort:
  !(n:num) (e:CL_Expr) (d:num) (bs:CL_Expr list) (s:CL_Level).
    CL_Expr_stripPis n e = SOME (bs, CL_Expr_sort s) ==>
    (?(fvs:CL_Expr list). CL_openPisAtFvars n e d = SOME (fvs, CL_Expr_sort s))
Proof
  Induct >> simp [CL_Expr_stripPis_def, CL_openPisAtFvars_def] >>
  Cases >> simp [CL_Expr_stripPis_def, CL_openPisAtFvars_def,
                 OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> gvs [] >>
  rename1 `CL_Expr_stripPis n body = SOME (bs, CL_Expr_sort s)` >>
  rename1 `CL_Expr_fvar d ty` >>
  qabbrev_tac `v = CL_Expr_fvar d ty` >>
  `IS_SOME (CL_Expr_stripPis n (CL_Expr_instantiate1 body v 0))` by
    (irule CL_Expr_stripPis_instantiate1_isSome >> simp []) >>
  Cases_on `CL_Expr_stripPis n (CL_Expr_instantiate1 body v 0)` >> gvs [] >>
  rename1 `SOME p` >> PairCases_on `p` >>
  drule_all_then strip_assume_tac CL_Expr_stripPis_instantiate1_eq >>
  gvs [CL_Expr_instantiate1_def] >>
  first_x_assum (drule_then (qspec_then `d + 1` strip_assume_tac)) >>
  simp []
QED

(* Lean: ConLeche.Model.Expr.ReadsAt  Model_Inductives_StructFrameKit.lean:398 *)
Definition CL_Model_Expr_ReadsAt_def:
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_const n _) <=>
     P n) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_app f a) <=>
     CL_Model_Expr_ReadsAt P env f /\ CL_Model_Expr_ReadsAt P env a) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_lam ty b) <=>
     CL_Model_Expr_ReadsAt P env ty /\ CL_Model_Expr_ReadsAt P env b) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_forallE ty b) <=>
     CL_Model_Expr_ReadsAt P env ty /\ CL_Model_Expr_ReadsAt P env b) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_letE ty v b) <=>
     CL_Model_Expr_ReadsAt P env ty /\ CL_Model_Expr_ReadsAt P env v /\ CL_Model_Expr_ReadsAt P env b) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_proj _ _ e) <=>
     CL_Model_Expr_ReadsAt P env e) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_lit (CL_Literal_natVal _)) <=>
     CL_natLitSupported env ==> P CL_natZeroName /\ P CL_natSuccName) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     (CL_Expr_lit (CL_Literal_strVal _)) <=>
     CL_strLitSupported env ==>
     P CL_stringOfListName /\
     P CL_listNilName /\
     P CL_listConsName /\
     P CL_charName /\
     P CL_charOfNatName /\
     P CL_natZeroName /\
     P CL_natSuccName) /\
  ((CL_Model_Expr_ReadsAt : (CL_Name -> bool) -> CL_Env -> CL_Expr -> bool) (P:CL_Name -> bool) (env:CL_Env)
     _ <=>
     T)
End

(* Lean: ConLeche.Model.Expr.ReadsAt.instantiate1  Model_Inductives_StructFrameKit.lean:414 *)
Theorem CL_Model_Expr_ReadsAt_instantiate1:
  !(P:CL_Name -> bool) (env:CL_Env) (v:CL_Expr).
    CL_Model_Expr_ReadsAt P env v ==>
    (!(e:CL_Expr) (k:num).
       CL_Model_Expr_ReadsAt P env e ==> CL_Model_Expr_ReadsAt P env (CL_Expr_instantiate1 e v k))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Model_Expr_ReadsAt_def] >>
  rw [CL_Model_Expr_ReadsAt_def]
QED

(* Lean: ConLeche.Model.denote_agree_of_readsAt  Model_Inductives_StructFrameKit.lean:433 *)
Theorem CL_Model_denote_agree_of_readsAt:
  !(acval1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval2:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (P:CL_Name -> bool).
    (!(n:CL_Name). P n ==> acval1 n = acval2 n) ==>
    (!(d:num) (e:CL_Expr).
       CL_Model_Expr_ReadsAt P env e ==>
       CL_Verify_denote acval1 env phi d e = CL_Verify_denote acval2 env phi d e)
Proof
  `!acval1 env phi d e acval2 P.
    (!n. P n ==> acval1 n = acval2 n) ==>
    CL_Model_Expr_ReadsAt P env e ==>
    CL_Verify_denote acval1 env phi d e = CL_Verify_denote acval2 env phi d e`
    suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >>
  simp [CL_Model_Expr_ReadsAt_def, CL_Verify_denote_def] >>
  rpt strip_tac
  >>
  let
    val use_ih =
      qpat_x_assum `!av Q. _ ==> CL_Model_Expr_ReadsAt Q _ _ ==> _`
        (qspecl_then [`acval2`, `P`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- fs [CL_Model_Expr_ReadsAt_instantiate1,
                      CL_Model_Expr_ReadsAt_def] >>
      strip_tac
  in
    rpt use_ih >> fs [] >>
    rpt (BasicProvers.CASE_TAC >> gvs [] >> rpt use_ih >> fs [])
  end
QED
