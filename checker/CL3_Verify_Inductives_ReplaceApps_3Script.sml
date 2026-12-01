Theory CL3_Verify_Inductives_ReplaceApps_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_InferLemmas_1
  CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem replaceApps_phApp_app_zero[local]:
  !b a x. CL_Expr_phAppQ b (CL_Expr_app a x) 0 = NONE
Proof
  rpt gen_tac >> Cases_on `x` >> simp [CL_Expr_phAppQ_def]
QED

(* Lean: ConLeche.Expr.phApp?_argsLen  Verify_Inductives_ReplaceApps.lean:248 *)
Theorem CL_Expr_phAppQ_argsLen:
  !(b:num) (n:num) (e:CL_Expr) (p:CL_Name # CL_Level list).
    CL_Expr_phAppQ b e n = SOME p ==> LENGTH (CL_Expr_getAppArgs e) = n
Proof
  gen_tac >> Induct_on `n`
  >- (Cases_on `e` >> simp [CL_Expr_phAppQ_def, CL_Expr_getAppArgs_def, replaceApps_phApp_app_zero])
  >> Cases_on `e` >> simp [CL_Expr_phAppQ_def]
  >> rename1 `CL_Expr_phAppQ b (CL_Expr_app a x) (SUC n)`
  >> Cases_on `x` >> simp [CL_Expr_phAppQ_def, CL_Expr_getAppArgs_def]
  >> rw [] >> res_tac >> simp []
QED

val replaceApps_eqs =
  CONJUNCTS (REWRITE_RULE [CL_Option_getD_def] CL_Expr_replaceApps_def);
val replaceApps_app_eq = List.nth (replaceApps_eqs, 0);
val replaceApps_const_eq = List.nth (replaceApps_eqs, 1);

Theorem replaceApps_getAppArgs_mkAppN[local]:
  !args f. CL_Expr_getAppArgs (CL_Expr_mkAppN f args) = CL_Expr_getAppArgs f ++ args
Proof
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_getAppArgs_def]
  >> ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp []
QED

Theorem replaceApps_hit_aux[local]:
  !f b n e c v h.
    f c v = SOME h /\ CL_Expr_phAppQ b e n = SOME (c,v) ==>
    CL_Expr_replaceApps f b n e = h
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_phAppQ_def, replaceApps_const_eq, replaceApps_app_eq,
        CL_Expr_appHoleQ_def] >> rw [] >> simp []
QED

(* Lean: ConLeche.Expr.replaceApps_mkAppN_hit  Verify_Inductives_ReplaceApps.lean:264 *)
Theorem CL_Expr_replaceApps_mkAppN_hit:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (c:CL_Name) (v:CL_Level list) (h:CL_Expr) (phs:CL_Expr list).
    f c v = SOME h ==>
    CL_Expr_phAppQ b (CL_Expr_mkAppN (CL_Expr_const c v) phs) n = SOME (c, v) ==>
    (!(rest:CL_Expr list).
       CL_Expr_replaceApps f b n (CL_Expr_mkAppN (CL_Expr_const c v) (phs ++ rest)) =
         CL_Expr_mkAppN h (MAP (\(x:CL_Expr). CL_Expr_replaceApps f b n x) rest))
Proof
  rpt gen_tac >> rpt disch_tac
  >> `LENGTH phs = n` by
       (drule CL_Expr_phAppQ_argsLen >> simp [replaceApps_getAppArgs_mkAppN,
                                             CL_Expr_getAppArgs_def])
  >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp [CL_Expr_mkAppN_def]
      >> qspecl_then [`f`, `b`, `n`, `CL_Expr_mkAppN (CL_Expr_const c v) phs`,
                      `c`, `v`, `h`] mp_tac replaceApps_hit_aux
      >> simp [])
  >> rpt strip_tac
  >> simp [SNOC_APPEND, APPEND_ASSOC, MAP_APPEND, CL_Expr_mkAppN_append_one,
           replaceApps_app_eq]
  >> rename1 `CL_Expr_appHoleQ f b n (CL_Expr_app (CL_Expr_mkAppN (CL_Expr_const c v) (phs ++ pre)) x)`
  >> `CL_Expr_appHoleQ f b n (CL_Expr_app (CL_Expr_mkAppN (CL_Expr_const c v) (phs ++ pre)) x) = NONE` by
       (simp [CL_Expr_appHoleQ_def] >> CASE_TAC >> simp []
        >> drule CL_Expr_phAppQ_argsLen
        >> simp [GSYM CL_Expr_mkAppN_append_one, replaceApps_getAppArgs_mkAppN,
                 CL_Expr_getAppArgs_def, LENGTH_APPEND])
  >> simp []
QED

(* Lean: ConLeche.Expr.phApp?_instantiate1_fvar  Verify_Inductives_ReplaceApps.lean:307 *)
Theorem CL_Expr_phAppQ_instantiate1_fvar:
  !(b:num) (N:num) (i:num) (ty:CL_Expr).
    ~(b <= i /\ i < b + N) ==>
    (!(n:num).
       n <= N ==>
       (!(e:CL_Expr) (k:num).
          CL_Expr_phAppQ b (CL_Expr_instantiate1 e (CL_Expr_fvar i ty) k) n = CL_Expr_phAppQ b e n))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `n`
  >- (simp [] >> rpt gen_tac >> Cases_on `e`
      >> simp [CL_Expr_instantiate1_def, CL_Expr_phAppQ_def, replaceApps_phApp_app_zero]
      >> rw [] >> simp [CL_Expr_phAppQ_def])
  >> strip_tac
  >> `n <= N /\ i <> b + n` by decide_tac
  >> rpt gen_tac >> Cases_on `e`
  >> simp [CL_Expr_instantiate1_def, CL_Expr_phAppQ_def]
  >> TRY (rw [] >> simp [CL_Expr_phAppQ_def] >> NO_TAC)
  >> rename1 `_ = CL_Expr_phAppQ b (CL_Expr_app a x) (SUC n)`
  >> Cases_on `x` >> simp [CL_Expr_instantiate1_def, CL_Expr_phAppQ_def]
  >> rw [] >> simp [CL_Expr_phAppQ_def]
QED

(* Lean: ConLeche.Expr.replaceApps_instantiate1_fvar  Verify_Inductives_ReplaceApps.lean:343 *)
Theorem CL_Expr_replaceApps_instantiate1_fvar:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list) (h:CL_Expr). f c us = SOME h ==> CL_Expr_looseBVarsBounded 0 h) ==>
    (!(i:num) (ty:CL_Expr).
       ~(b <= i /\ i < b + n) ==>
       (!(e:CL_Expr) (k:num).
          CL_Expr_replaceApps f b n (CL_Expr_instantiate1 e (CL_Expr_fvar i ty) k) =
            CL_Expr_instantiate1 (CL_Expr_replaceApps f b n e) (CL_Expr_fvar i ty) k))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac
  >> `!a x k.
        CL_Expr_appHoleQ f b n
          (CL_Expr_app (CL_Expr_instantiate1 a (CL_Expr_fvar i ty) k)
                       (CL_Expr_instantiate1 x (CL_Expr_fvar i ty) k)) =
        CL_Expr_appHoleQ f b n (CL_Expr_app a x)` by
       (rpt gen_tac
        >> qspecl_then [`b`, `n`, `i`, `ty`] mp_tac CL_Expr_phAppQ_instantiate1_fvar
        >> impl_tac >- FIRST_ASSUM ACCEPT_TAC
        >> disch_then (qspec_then `n` mp_tac)
        >> impl_tac >- simp []
        >> disch_then (qspecl_then [`CL_Expr_app a x`, `k`] mp_tac)
        >> PURE_REWRITE_TAC [CL_Expr_instantiate1_def]
        >> disch_tac >> simp [CL_Expr_appHoleQ_def])
  >> `!e h k. CL_Expr_appHoleQ f b n e = SOME h ==>
               CL_Expr_instantiate1 h (CL_Expr_fvar i ty) k = h` by
       (rpt strip_tac
        >> `?c us. f c us = SOME h` by
             (qpat_x_assum `CL_Expr_appHoleQ f b n e = SOME h` mp_tac
              >> simp [CL_Expr_appHoleQ_def] >> CASE_TAC >> simp [] >> metis_tac [])
        >> irule CL_Expr_instantiate1_eq_self
        >> qspecl_then [`0`, `k`] mp_tac CL_Expr_looseBVarsBounded_mono
        >> simp [] >> disch_then irule >> res_tac)
  >> Induct
  >> simp (CL_Expr_instantiate1_def :: replaceApps_eqs)
  >- (rw [] >> simp [CL_Expr_replaceApps_def])
  >> rpt gen_tac >> CASE_TAC >> simp [CL_Expr_instantiate1_def]
  >> drule_then (qspec_then `k` assume_tac) (ASSUME
       ``!e h k. CL_Expr_appHoleQ f b n e = SOME h ==>
                 CL_Expr_instantiate1 h (CL_Expr_fvar i ty) k = h``)
  >> simp []
QED

(* Lean: ConLeche.Expr.WScoped_of_leaves  Verify_Inductives_ReplaceApps.lean:391 *)
Theorem CL_Expr_WScoped_of_leaves:
  !(e:CL_Expr) (d:num).
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l < d /\ CL_Expr_WScoped (FST l) (SND l)) ==>
    CL_Expr_WScoped d e
Proof
  Induct >> simp [CL_Expr_fvarLeaves_def, CL_Expr_WScoped_def, MEM_APPEND,
                  DISJ_IMP_THM, FORALL_AND_THM] >> metis_tac []
QED
