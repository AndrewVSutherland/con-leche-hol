Theory CL3_Model_RuleEqsSound_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CL3_Denotes_1 CLT_Model_Env_Laws CL_Verify_EnvWF_1 CLT_Kernel_Env CLT3_Kernel_Inductives_IotaRead CLT_Term_Syntax
  CL_Model_Rules_RedSoundKit_4 CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_SetTheory_Derive_Pt
  CL_Verify_InferLemmas_1 CL_Semantics_Kit_1 CLT3_IsModel CL_Verify_InstLevels_1 CL_Model_Reading_Levels_2
  CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CL_Model_Rules_RedSoundKit_3
  CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CL_Semantics_Interp_1 CLT_Kernel_ExprOps CLT_Kernel_Level CLT3_Kernel_ExprOps
  CL_Semantics_WellDenoted_1 CLT_SetModel_Ops CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names
  CLT_Verify_Shift CLT_Kernel_Inductives_IotaEq CL_Verify_Denote_Shift_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_1
  CLT_Verify_EnvWF CLT_Verify_Level CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Verify_Denote_TeleOpen_1
  CL3_Verify_Close_1 CL3_Denotes_1 CL3_Verify_InstLevels_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2
  CL3_Model_IndPointKit_1 CL3_Verify_Level_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Model_RuleEqsSound_1 CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3
  CL3_Model_RuleEqsSound_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ruleEq_mem_filterMap[local]:
  !xs f y. MEM y (CL_List_filterMap f xs) <=> ?x. MEM x xs /\ f x = SOME y
Proof
  Induct >> simp [CL_List_filterMap_def] >> rpt gen_tac >>
  Cases_on `f h` >> simp [RIGHT_AND_OVER_OR, EXISTS_OR_THM, EQ_SYM_EQ]
QED

Theorem ruleEq_source[local]:
  !env e. MEM e (CL_ruleEqs env) ==>
    ?cv mI rP isK rules rl.
      CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
      MEM rl rules /\ CL_iotaEq (CL_Env_findQ env) cv mI rP rl = SOME e
Proof
  simp_tac pure_ss [CL_ruleEqs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs [] >>
  rename1 `MEM c env.consts` >>
  Cases_on `CL_Env_findQ env (CL_ConstantInfo_name c)` >> gvs [] >>
  Cases_on `x` >>
  gvs [ruleEq_mem_filterMap] >>
  drule CL_Env_findQ_name >> fs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac []
QED

Theorem ruleEq_fits_cut[local]:
  !L cval env phi rho rho' ds fs b vs.
    CL_SetTheory L /\ LENGTH vs = LENGTH ds + LENGTH fs /\
    CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b (ds ++ fs)) vs rho' b ==>
    let xs = TAKE (LENGTH ds) vs; ys = DROP (LENGTH ds) vs in
    LENGTH xs = LENGTH ds /\ LENGTH ys = LENGTH fs /\
    rho' = CL_Model_consN ys (CL_Model_consN xs rho) /\
    (!z. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE z ds)
                      xs (CL_Model_consN xs rho) z) /\
    (!z. CL_Model_Fits L cval env phi (CL_Model_consN xs rho)
               (FOLDR CL_Expr_forallE z fs) ys rho' z)
Proof
  rpt gen_tac >> strip_tac >> simp [LET_THM] >>
  `LENGTH ds <= LENGTH vs` by fs [LESS_EQ_ADD] >>
  `LENGTH (TAKE (LENGTH ds) vs) = LENGTH ds /\
   LENGTH (DROP (LENGTH ds) vs) = LENGTH fs`
    by fs [LENGTH_TAKE, LENGTH_DROP, LESS_EQ_ADD] >>
  `CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b (ds ++ fs))
                  (TAKE (LENGTH ds) vs ++ DROP (LENGTH ds) vs) rho' b`
    by fs [TAKE_DROP] >>
  drule_all CL_Model_Fits_split >> strip_tac >>
  `R1 = FOLDR CL_Expr_forallE b fs /\ rho1 = CL_Model_consN (TAKE (LENGTH ds) vs) rho /\
    !z. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE z ds)
                         (TAKE (LENGTH ds) vs) rho1 z`
    by (qpat_x_assum `CL_Model_Fits _ _ _ _ _ _ (TAKE _ _) _ _` mp_tac >>
        disch_then (fn h => first_assum (fn law =>
           mp_tac (Q.SPECL [`ds ++ fs`, `b`] (MATCH_MP (MATCH_MP CL_Model_Fits_foldr_prefix law) h)))) >>
        fs [TAKE_APPEND1, DROP_APPEND1, LESS_EQ_ADD]) >>
  gvs [] >>
  qpat_x_assum `CL_Model_Fits _ _ _ _ _ _ (DROP _ _) _ _`
     (fn h => first_assum (fn law =>
         mp_tac (Q.SPECL [`fs`, `b`] (MATCH_MP (MATCH_MP CL_Model_Fits_foldr_prefix law) h)))) >>
  simp [] >> strip_tac >> simp []
QED

Theorem ruleEq_shape[local]:
  !env e. MEM e (CL_ruleEqs env) ==>
    ?ds u ty lhs rhs. e = FOLDR CL_Expr_forallE
      (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs) ds
Proof
  rpt strip_tac >> drule ruleEq_source >> strip_tac >>
  drule CL_Model_iotaEq_inv >> strip_tac >>
  qpat_x_assum `e = FOLDR CL_Expr_forallE _ _`
    (fn h => let
      val [_, eq, ds] = snd (strip_comb (rhs (concl h)))
      val (l, r) = dest_comb eq
      val (t, lhs) = dest_comb (rand l)
      val (q, ty) = dest_comb (rand t)
      val [u] = #1 (listSyntax.dest_list (rand (rand q)))
    in map_every exists_tac [ds, u, ty, lhs, r] >> ACCEPT_TAC h
    end)
QED

Theorem ruleEq_lhs_inv[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (nm:CL_Name) us (ind:CL_Expr list) major (rho:num -> 'V) (xs:'V list) fs rP nF L1.
  CL_SetTheory L /\ LENGTH xs = rP /\ LENGTH fs = nF ==>
  CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_mkAppN (CL_Expr_const nm us)
       (MAP (\i. CL_Expr_bvar (rP + nF - 1 - i)) (COUNT_LIST rP) ++ ind ++ [major])) L1 ==>
  ?F Is Maj. CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho)) (CL_Expr_const nm us) F /\
    LENGTH Is = LENGTH ind /\
    (!i. i < LENGTH ind ==> CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho)) (EL i ind) (EL i Is)) /\
    CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho)) major Maj /\
    L1 = FOLDL (CL_SetTheory_app L) F (xs ++ Is ++ [Maj])
Proof
  rpt strip_tac >> drule_all CL_Model_Denotes_mkAppN_inv >> strip_tac >>
  qabbrev_tac `rho' = CL_Model_consN fs (CL_Model_consN xs rho)` >>
  qabbrev_tac `xsB = MAP (\i. CL_Expr_bvar (rP + nF - 1 - i)) (COUNT_LIST rP)` >>
  `LENGTH Xs = rP + LENGTH ind + 1` by fs [LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST, Abbr`xsB`] >>
  `!i. i < rP ==> EL i Xs = EL i xs` by (
    rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >>
    simp [Abbr`xsB`, LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST, EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST] >> strip_tac >>
    drule_all CL_Model_Denotes_bvar_inv >> strip_tac >> simp [Abbr`rho'`] >>
    qspecl_then [`fs`,`CL_Model_consN xs rho`,`nF + rP - (i + 1)`] mp_tac CL_Model_consN_ge >> impl_tac >- simp [] >> disch_then SUBST1_TAC >>
    qspecl_then [`xs`,`rho`,`nF + rP - (i + 1) - LENGTH fs`] mp_tac CL_Model_consN_lt >> impl_tac >- simp [] >> disch_then SUBST1_TAC >>
    simp []) >>
  `TAKE rP Xs = xs` by (irule LIST_EQ >> simp [LENGTH_TAKE, EL_TAKE]) >>
  `Xs = xs ++ TAKE (LENGTH ind) (DROP rP Xs) ++ [EL (rP + LENGTH ind) Xs]` by
     (qspecl_then [`Xs`,`rP`,`LENGTH ind`] mp_tac CL_Model_list_split3 >> simp []) >>
  qexistsl_tac [`FF`, `TAKE (LENGTH ind) (DROP rP Xs)`, `EL (rP + LENGTH ind) Xs`] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- simp [LENGTH_TAKE, LENGTH_DROP]
  >- (rpt strip_tac >> qpat_x_assum `!i. i < LENGTH (_ ++ _ ++ _) ==> _` (qspec_then `rP + i` mp_tac) >>
      simp [Abbr`xsB`, LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST, EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, EL_TAKE, EL_DROP])
  >- (qpat_x_assum `!i. i < LENGTH (_ ++ _ ++ _) ==> _` (qspec_then `rP + LENGTH ind` mp_tac) >>
      simp [Abbr`xsB`, LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST, EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST])
  >- (qpat_x_assum `L1 = _` SUBST1_TAC >> AP_TERM_TAC >> first_assum ACCEPT_TAC)
QED

Theorem ruleEq_skip_fs[local]:
  !(xs:'V list) fs rho. CL_Model_skipAt 0 (LENGTH fs) (CL_Model_consN fs (CL_Model_consN xs rho)) = CL_Model_consN xs rho
Proof
  rpt gen_tac >> simp [FUN_EQ_THM, CL_Model_skipAt_def, CL_Model_consN_ge]
QED

Theorem ruleEq_fsB_val[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (xs:'V list) (fs:'V list) (rho:num -> 'V) (k:num) (X:'V) (rho':num -> 'V).
    CL_SetTheory L /\ k < LENGTH fs /\ Abbrev (rho' = CL_Model_consN fs (CL_Model_consN xs rho)) /\
    CL_Denotes L cval env phi rho' (CL_Expr_bvar (LENGTH fs - (k + 1))) X ==>
    X = EL k fs
Proof
  rpt strip_tac >> gvs [markerTheory.Abbrev_def] >> drule_all CL_Model_Denotes_bvar_inv >> strip_tac >>
  simp [CL_Model_consN_lt]
QED

Theorem ruleEq_lift_fs[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (xs:'V list) (fs:'V list) (rho:num -> 'V) (rho':num -> 'V) e X.
    CL_SetTheory L /\ Abbrev (rho' = CL_Model_consN fs (CL_Model_consN xs rho)) /\
    CL_Denotes L cval env phi rho' (CL_Expr_liftLooseBVars (LENGTH fs) 0 e) X ==>
    CL_Denotes L cval env phi (CL_Model_consN xs rho) e X
Proof
  rpt strip_tac >> gvs [markerTheory.Abbrev_def] >> drule CL_Model_Denotes_liftLooseBVars_inv >> disch_then drule >>
  simp [ruleEq_skip_fs]
QED

Theorem ruleEq_xsB_val[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (xs:'V list) (fs:'V list) (rho:num -> 'V) (i:num) (X:'V) (rho':num -> 'V).
    CL_SetTheory L /\ i < LENGTH xs /\ Abbrev (rho' = CL_Model_consN fs (CL_Model_consN xs rho)) /\
    CL_Denotes L cval env phi rho' (CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))) X ==>
    X = EL i xs
Proof
  rpt strip_tac >> gvs [markerTheory.Abbrev_def] >> drule_all CL_Model_Denotes_bvar_inv >> strip_tac >>
  simp [CL_Model_consN_ge, CL_Model_consN_lt]
QED

Theorem ruleEq_EL_xsB[local]:
  !(xs:'V list) (fs:'V list) (i:num) (B:CL_Expr list).
    i < LENGTH xs ==>
    EL i (MAP (\i. CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))) (COUNT_LIST (LENGTH xs)) ++ B) =
    CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))
Proof
  rpt strip_tac >> simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST]
QED

Theorem ruleEq_EL_fsB[local]:
  !(fs:'V list) (k:num) (n:num) (A:CL_Expr list).
    k < LENGTH fs /\ LENGTH A = n ==>
    EL (n + k) (A ++ MAP (\j. CL_Expr_bvar (LENGTH fs - (j + 1))) (COUNT_LIST (LENGTH fs))) =
    CL_Expr_bvar (LENGTH fs - (k + 1))
Proof
  rpt strip_tac >> simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST]
QED

Theorem ruleEq_EL_ps[local]:
  !(ps:CL_Expr list) (nF:num) (i:num) (B:CL_Expr list).
    i < LENGTH ps ==>
    EL i (MAP (\x. CL_Expr_liftLooseBVars nF 0 x) ps ++ B) = CL_Expr_liftLooseBVars nF 0 (EL i ps)
Proof
  rpt strip_tac >> simp [EL_APPEND_EQN, EL_MAP, LENGTH_MAP]
QED

Theorem ruleEq_major_inv[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (c:CL_Name) lv (ps:CL_Expr list) (rho:num -> 'V) (xs:'V list) fs nF Maj.
  CL_SetTheory L /\ LENGTH fs = nF ==>
  CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_mkAppN (CL_Expr_const c lv)
       (MAP (\x. CL_Expr_liftLooseBVars nF 0 x) ps ++ MAP (\j. CL_Expr_bvar (nF - 1 - j)) (COUNT_LIST nF))) Maj ==>
  ?Cv Ps. CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho)) (CL_Expr_const c lv) Cv /\
    LENGTH Ps = LENGTH ps /\
    (!i. i < LENGTH ps ==> CL_Denotes L cval env phi (CL_Model_consN xs rho) (EL i ps) (EL i Ps)) /\
    Maj = FOLDL (CL_SetTheory_app L) Cv (Ps ++ fs)
Proof
  rpt strip_tac >> drule_all CL_Model_Denotes_mkAppN_inv >> strip_tac >>
  gvs [LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST] >>
  qabbrev_tac `rho' = CL_Model_consN fs (CL_Model_consN xs rho)` >>
  `!i. i < LENGTH ps ==> CL_Denotes L cval env phi (CL_Model_consN xs rho) (EL i ps) (EL i Xs)` by (
    rpt strip_tac >>
    `EL i (MAP (\x. CL_Expr_liftLooseBVars (LENGTH fs) 0 x) ps ++
        MAP (\j. CL_Expr_bvar (LENGTH fs - (j + 1))) (COUNT_LIST (LENGTH fs))) = CL_Expr_liftLooseBVars (LENGTH fs) 0 (EL i ps)`
      by simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST] >>
    qpat_assum `!i. i < _ ==> CL_Denotes _ _ _ _ _ (EL i (_ ++ _)) _` (qspec_then `i` mp_tac) >> impl_tac >- decide_tac >>
    pop_assum (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> disch_then assume_tac >>
    drule_all ruleEq_lift_fs >> simp []) >>
  `!k. k < LENGTH fs ==> EL (LENGTH ps + k) Xs = EL k fs` by (
    rpt strip_tac >>
    `EL (LENGTH ps + k) (MAP (\x. CL_Expr_liftLooseBVars (LENGTH fs) 0 x) ps ++
        MAP (\j. CL_Expr_bvar (LENGTH fs - (j + 1))) (COUNT_LIST (LENGTH fs))) = CL_Expr_bvar (LENGTH fs - (k + 1))`
      by simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST] >>
    qpat_assum `!i. i < _ ==> CL_Denotes _ _ _ _ _ (EL i (_ ++ _)) _` (qspec_then `LENGTH ps + k` mp_tac) >> impl_tac >- decide_tac >>
    pop_assum (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> disch_then assume_tac >>
    drule_all ruleEq_fsB_val >> simp []) >>
  `Xs = TAKE (LENGTH ps) Xs ++ fs` by (
    irule LIST_EQ >> simp [LENGTH_TAKE, EL_APPEND_EQN, EL_TAKE] >> rpt strip_tac >>
    Cases_on `x < LENGTH ps` >> simp [EL_TAKE] >>
    first_x_assum (qspec_then `x - LENGTH ps` mp_tac) >> simp []) >>
  qexistsl_tac [`FF`, `TAKE (LENGTH ps) Xs`] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- simp [LENGTH_TAKE]
  >- (rpt strip_tac >> simp [EL_TAKE])
  >- (AP_TERM_TAC >> first_assum ACCEPT_TAC)
QED

Theorem ruleEq_rhs_inv[local]:
  !(L:'V CL_SetTheory_ops) cval env phi (R0:CL_Expr) (rho:num -> 'V) (xs:'V list) fs rP nF R.
  CL_SetTheory L /\ LENGTH xs = rP /\ LENGTH fs = nF ==>
  CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_mkAppN R0
       (MAP (\i. CL_Expr_bvar (rP + nF - 1 - i)) (COUNT_LIST rP) ++ MAP (\j. CL_Expr_bvar (nF - 1 - j)) (COUNT_LIST nF))) R ==>
  ?Rv. CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho)) R0 Rv /\
    R = FOLDL (CL_SetTheory_app L) Rv (xs ++ fs)
Proof
  rpt strip_tac >> drule_all CL_Model_Denotes_mkAppN_inv >> strip_tac >>
  gvs [LENGTH_APPEND, LENGTH_MAP, LENGTH_COUNT_LIST] >>
  qabbrev_tac `rho' = CL_Model_consN fs (CL_Model_consN xs rho)` >>
  `!i. i < LENGTH xs ==> EL i Xs = EL i xs` by (
    rpt strip_tac >>
    `EL i (MAP (\i. CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))) (COUNT_LIST (LENGTH xs)) ++
        MAP (\j. CL_Expr_bvar (LENGTH fs - (j + 1))) (COUNT_LIST (LENGTH fs))) = CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))`
      by simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST] >>
    qpat_assum `!i. i < _ ==> CL_Denotes _ _ _ _ _ (EL i (_ ++ _)) _` (qspec_then `i` mp_tac) >> impl_tac >- decide_tac >>
    pop_assum (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> disch_then assume_tac >>
    drule_all ruleEq_xsB_val >> simp []) >>
  `!k. k < LENGTH fs ==> EL (LENGTH xs + k) Xs = EL k fs` by (
    rpt strip_tac >>
    `EL (LENGTH xs + k) (MAP (\i. CL_Expr_bvar (LENGTH fs + LENGTH xs - (i + 1))) (COUNT_LIST (LENGTH xs)) ++
        MAP (\j. CL_Expr_bvar (LENGTH fs - (j + 1))) (COUNT_LIST (LENGTH fs))) = CL_Expr_bvar (LENGTH fs - (k + 1))`
      by simp [EL_APPEND_EQN, EL_MAP, EL_COUNT_LIST, LENGTH_MAP, LENGTH_COUNT_LIST] >>
    qpat_assum `!i. i < _ ==> CL_Denotes _ _ _ _ _ (EL i (_ ++ _)) _` (qspec_then `LENGTH xs + k` mp_tac) >> impl_tac >- decide_tac >>
    pop_assum (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> disch_then assume_tac >>
    drule_all ruleEq_fsB_val >> simp []) >>
  `Xs = xs ++ fs` by (
    irule LIST_EQ >> simp [EL_APPEND_EQN] >> rpt strip_tac >>
    Cases_on `x < LENGTH xs` >> simp [] >>
    first_x_assum (qspec_then `x - LENGTH xs` mp_tac) >> simp []) >>
  qexists_tac `FF` >> simp []
QED

Theorem ruleEq_const_val[local]:
  !L (cval:CL_Name -> (CL_Name -> num) -> 'V) env phi rho n us ci x.
    CL_Env_findQ env n = SOME ci /\ CL_Denotes L cval env phi rho (CL_Expr_const n us) x ==>
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
    x = cval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  simp [Once CL_Denotes_cases]
QED

Theorem ruleEq_model_info[local]:
  !L env (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) blocks phi n c.
    CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a blocks /\ CL_Env_findQ env n = SOME c ==>
    CL_ConstWF env c /\ CL_CtorWF c /\
    ?t. CL_Verify_denote a env phi 0 (CL_ConstantInfo_toConstantVal c).type = SOME t /\
        !rho. L.Mem (CL_Semantics_interp L rho (a (CL_ConstantInfo_name c) phi))
                    (CL_Semantics_interp L rho t)
Proof
  rpt gen_tac >> strip_tac >> drule CL_Env_findQ_mem >> strip_tac >>
  fs [CL_Model_EnvModel_def, CL_Model_EnvModelM_def, CL_EnvWF_def] >>
  metis_tac []
QED

Theorem ruleEq_consN_agree[local]:
  !xs (rho:num -> 'V) sigma i.
  i < LENGTH xs ==> CL_Model_consN xs rho i = CL_Model_consN xs sigma i
Proof
  simp [CL_Model_consN_lt]
QED

Theorem ruleEq_skip_consN[local]:
  !ys fs (rho:num -> 'V).
  CL_Model_skipAt (LENGTH ys) (LENGTH fs) (CL_Model_consN ys (CL_Model_consN fs rho)) =
  CL_Model_consN ys rho
Proof
  rpt gen_tac >> simp [FUN_EQ_THM, CL_Model_skipAt_def] >> rpt gen_tac >>
  Cases_on `x < LENGTH ys` >> simp [CL_Model_consN_lt, CL_Model_consN_ge] >>
  `LENGTH ys <= x + LENGTH fs /\ LENGTH fs <= x + LENGTH fs - LENGTH ys` by decide_tac >>
  simp [CL_Model_consN_ge] >> AP_TERM_TAC >> decide_tac
QED

Theorem ruleEq_ins_consN[local]:
  !xs ys (rho:num -> 'V).
  CL_Model_insAt (LENGTH ys) (REVERSE xs) (CL_Model_consN ys rho) =
  CL_Model_consN ys (CL_Model_consN xs rho)
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> gen_tac >>
  Cases_on `x < LENGTH ys` >- simp [CL_Model_insAt_def, CL_Model_consN_lt] >>
  `LENGTH ys <= x` by decide_tac >>
  Cases_on `x - LENGTH ys < LENGTH xs` >-
    (asm_simp_tac pure_ss [CL_Model_insAt_def, CL_Model_consN_ge, LENGTH_REVERSE, EL_REVERSE, CL_Model_consN_lt] >>
     simp [] >> AP_THM_TAC >> AP_TERM_TAC >> simp [PRE_SUB1] >> decide_tac) >>
  `LENGTH ys <= x - LENGTH xs` by decide_tac >>
  asm_simp_tac pure_ss [CL_Model_insAt_def, CL_Model_consN_ge, LENGTH_REVERSE] >>
  `LENGTH xs <= x - LENGTH ys` by decide_tac >>
  asm_simp_tac pure_ss [CL_Model_consN_ge] >> simp [] >> AP_TERM_TAC >> decide_tac
QED

Theorem ruleEq_unlift_body[local]:
  !L cval env phi (rho:num -> 'V) xs fs (es:CL_Expr list) (ys:'V list) body TT.
    CL_SetTheory L /\ LENGTH es = LENGTH ys /\
    (!i. i < LENGTH es ==> CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
                         (EL i es) (EL i ys)) /\
    CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
      (CL_Expr_instantiateLift (CL_Expr_liftLooseBVars (LENGTH fs) (LENGTH ys) body) es 0) TT ==>
    CL_Denotes L cval env phi (CL_Model_consN (xs ++ REVERSE ys) rho) body TT
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH ys = LENGTH es` by simp [] >>
  `!i. CL_Model_consN fs (CL_Model_consN xs rho) (i + 0) = CL_Model_consN fs (CL_Model_consN xs rho) i`
    by simp [] >>
  drule_all CL_Model_Denotes_instantiateLift_inv >> strip_tac >>
  `CL_Model_insAt 0 ys (CL_Model_consN fs (CL_Model_consN xs rho)) =
     CL_Model_consN (REVERSE ys) (CL_Model_consN fs (CL_Model_consN xs rho))`
    by metis_tac [CL_Model_insAt_zero_reverse, REVERSE_REVERSE] >>
  fs [] >> drule_all CL_Model_Denotes_liftLooseBVars_inv >>
  simp [SIMP_RULE (srw_ss ()) [LENGTH_REVERSE] (Q.SPEC `REVERSE (ys:'V list)` ruleEq_skip_consN), CL_Model_consN_append]
QED

Theorem ruleEq_tele_body[local]:
  !L a env phi (rho:num -> 'V) (vs:'V list) ds e body ta Y.
     CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\
     ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
     CL_Verify_denote a env phi 0 e = SOME ta /\
     e = FOLDR CL_Expr_forallE body ds /\ LENGTH vs = LENGTH ds /\
     CL_Model_TeleFit L rho ta vs Y ==>
     CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN vs rho) body Y
Proof
  rpt gen_tac >> strip_tac >>
  `CL_Expr_fvarsBelow 0 e` by metis_tac [CL_Model_fvarsBelow_zero_of_not_hasFvar] >>
  `IS_SOME (CL_Expr_stripPis (LENGTH vs) e)` by simp [CL_Model_stripPis_foldr] >>
  drule_all CL_Model_Fits_of_teleFit >>
  simp [CL_Expr_closeN_of_hasFvar] >> strip_tac >>
  drule CL_Model_Fits_foldr_prefix >> disch_then drule >>
  disch_then (qspecl_then [`ds`,`body`] mp_tac) >> simp [] >> strip_tac >> fs []
QED

Theorem ruleEq_uninst_field[local]:
  !L cval env phi (rho:num -> 'V) sigma (xs:'V list) fs ps Ps arg x.
    CL_SetTheory L /\ LENGTH ps = LENGTH Ps /\
    (!i. i < LENGTH ps ==> CL_Denotes L cval env phi (CL_Model_consN xs rho) (EL i ps) (EL i Ps)) /\
    CL_Expr_looseBVarsBounded (LENGTH Ps + LENGTH fs) arg /\
    CL_Denotes L cval env phi (CL_Model_consN fs (CL_Model_consN xs rho))
      (CL_Expr_instantiateLift arg (REVERSE ps) (LENGTH fs)) x ==>
    CL_Denotes L cval env phi (CL_Model_consN (Ps ++ fs) sigma) arg x
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH (REVERSE Ps) = LENGTH (REVERSE ps)` by simp [] >>
  `!j. j < LENGTH (REVERSE ps) ==>
       CL_Denotes L cval env phi (CL_Model_consN xs rho) (EL j (REVERSE ps)) (EL j (REVERSE Ps))`
    by (rpt strip_tac >> fs [LENGTH_REVERSE] >> simp [EL_REVERSE] >>
        first_x_assum irule >> decide_tac) >>
  `!i. CL_Model_consN fs (CL_Model_consN xs rho) (i + LENGTH fs) = CL_Model_consN xs rho i`
    by simp [CL_Model_consN_ge] >>
  drule_all CL_Model_Denotes_instantiateLift_inv >>
  simp [ruleEq_ins_consN, GSYM CL_Model_consN_append] >> strip_tac >>
  pop_assum (fn d => qpat_assum `CL_SetTheory L` (fn law => mp_tac (MATCH_MP (MATCH_MP CL_Model_Denotes_congr_below law) d))) >>
  disch_then (qspecl_then [`LENGTH Ps + LENGTH fs`, `CL_Model_consN (Ps ++ fs) (sigma:num -> 'V)`] mp_tac) >>
  disch_then (fn h => qpat_assum `CL_Expr_looseBVarsBounded _ arg` (fn hb => mp_tac (MATCH_MP h hb))) >>
  impl_tac >- (rpt strip_tac >> PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
               PURE_ONCE_REWRITE_TAC [Q.SPECL [`xs:'V list`, `(Ps:'V list) ++ fs`] CL_Model_consN_append] >>
               irule ruleEq_consN_agree >> fs []) >>
  disch_then ACCEPT_TAC
QED
Theorem ruleEq_spine_at[local]:
  !a env phi d ass tas j.
    CL_Verify_DenoteSpine a env phi d ass tas /\ j < LENGTH ass ==>
    CL_Verify_denote a env phi d (EL j ass) = SOME (EL j tas)
Proof
  rpt gen_tac >> strip_tac >>
  `j < LENGTH tas` by metis_tac [CL_Verify_DenoteSpine_length] >>
  drule CL_Verify_DenoteSpine_getD >>
  disch_then (qspecl_then [`CL_instInhabitedExpr`, `j`] mp_tac) >>
  simp [CL_Model_getD_of_lt]
QED

Theorem ruleEq_paired_index[local]:
  !L a env phi (rho:num -> 'V) sigma (xs:'V list) fs ps Ps b' b tas j X.
    CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\
    LENGTH ps = LENGTH Ps /\
    (!i. i < LENGTH ps ==> CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
                           (EL i ps) (EL i Ps)) /\
    CL_Expr_fvarsBelow (LENGTH Ps + LENGTH fs) b' /\ CL_Expr_looseBVarsBounded 0 b' /\
    CL_Expr_looseBVarsBounded (LENGTH Ps + LENGTH fs) b /\
    CL_Expr_closeN (LENGTH Ps + LENGTH fs) b' 0 = b /\
    CL_Verify_DenoteSpine a env phi (LENGTH Ps + LENGTH fs) (CL_Expr_getAppArgs b') tas /\
    j < LENGTH (CL_Expr_getAppArgs b) /\
    CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
      (CL_Expr_instantiateLift (EL j (CL_Expr_getAppArgs b)) (REVERSE ps) (LENGTH fs)) X ==>
    CL_Semantics_interp L (CL_Model_consN (Ps ++ fs) sigma) (EL j tas) = X
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `CL_Expr_getAppArgs b = MAP (\e. CL_Expr_closeN (LENGTH Ps + LENGTH fs) e 0) (CL_Expr_getAppArgs b')`
    by metis_tac [CL_Model_getAppArgs_closeN] >>
  `j < LENGTH (CL_Expr_getAppArgs b')` by fs [] >>
  `CL_Verify_denote a env phi (LENGTH Ps + LENGTH fs) (EL j (CL_Expr_getAppArgs b')) = SOME (EL j tas)`
    by metis_tac [ruleEq_spine_at] >>
  `MEM (EL j (CL_Expr_getAppArgs b')) (CL_Expr_getAppArgs b') /\ MEM (EL j (CL_Expr_getAppArgs b)) (CL_Expr_getAppArgs b)`
    by simp [EL_MEM] >>
  `CL_Expr_fvarsBelow (LENGTH Ps + LENGTH fs) (EL j (CL_Expr_getAppArgs b')) /\
   CL_Expr_looseBVarsBounded 0 (EL j (CL_Expr_getAppArgs b')) /\
   CL_Expr_looseBVarsBounded (LENGTH Ps + LENGTH fs) (EL j (CL_Expr_getAppArgs b))`
    by metis_tac [CL_Model_fvarsBelow_getAppArgs, CL_looseBVarsBounded_getAppArgs] >>
  `CL_Expr_closeN (LENGTH Ps + LENGTH fs) (EL j (CL_Expr_getAppArgs b')) 0 = EL j (CL_Expr_getAppArgs b)`
    by simp [EL_MAP] >>
  `CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN (Ps ++ fs) sigma)
      (EL j (CL_Expr_getAppArgs b)) X` by (irule ruleEq_uninst_field >> metis_tac []) >>
  drule_all CL_Model_Denotes_of_denote >>
  disch_then (qspec_then `CL_Model_consN (Ps ++ fs) (sigma:num -> 'V)` assume_tac) >>
  metis_tac [CL_Denotes_functional]
QED

Theorem ruleEq_pin_of_peel[local]:
  !L a env phi (rho:num -> 'V) sigma (xs:'V list) fs ps Ps
     ta b' b tc gamma ws restC (ts:CL_Term_Term list) rP mI.
    CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\ rP <= mI /\
    LENGTH ps = LENGTH Ps /\
    (!i. i < LENGTH ps ==> CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
                           (EL i ps) (EL i Ps)) /\
    CL_Expr_fvarsBelow (LENGTH Ps + LENGTH fs) b' /\ CL_Expr_looseBVarsBounded 0 b' /\
    CL_Expr_looseBVarsBounded (LENGTH Ps + LENGTH fs) b /\
    CL_Expr_closeN (LENGTH Ps + LENGTH fs) b' 0 = b /\
    CL_Verify_denote a env phi (LENGTH Ps + LENGTH fs) b' = SOME tc /\
    CL_Model_PiTeleAV (LENGTH Ps + LENGTH fs) ta gamma tc /\
    CL_Model_TeleFitPA L sigma ta ws restC /\
    MAP (CL_Semantics_interp L sigma) ws = Ps ++ fs /\
    (mI = rP \/ LENGTH (CL_Expr_getAppArgs b) = LENGTH Ps + (mI - rP)) /\
    (!i. i < mI - rP ==>
      CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
         (CL_Expr_instantiateLift (EL (LENGTH Ps + i) (CL_Expr_getAppArgs b)) (REVERSE ps) (LENGTH fs))
         (CL_Semantics_interp L sigma (CL_List_getD ts (rP + i) CL_Term_instInhabitedTerm))) ==>
    CL_Model_IotaIndexPin L sigma restC (LENGTH Ps) mI rP ts
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `mI = rP` >- (simp [CL_Model_IotaIndexPin_def] >>
    qexistsl_tac [`restC`,`[]`] >> simp [CL_Term_Term_mkAppN_def]) >>
  `LENGTH (CL_Expr_getAppArgs b) = LENGTH Ps + (mI - rP)` by metis_tac [] >>
  `LENGTH ws = LENGTH Ps + LENGTH fs` by metis_tac [LENGTH_MAP, LENGTH_APPEND] >>
  `restC = CL_Term_Term_instSeq ws (LENGTH ws - 1) tc` by metis_tac [CL_Model_teleFitPA_rest_eq] >>
  `CL_Verify_denote a env phi (LENGTH Ps + LENGTH fs)
    (CL_Expr_mkAppN (CL_Expr_getAppFn b') (CL_Expr_getAppArgs b')) = SOME tc`
    by (PURE_ONCE_REWRITE_TAC [CL_Expr_mkAppN_getApp] >> first_assum ACCEPT_TAC) >>
  drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
  `LENGTH vs = LENGTH (CL_Expr_getAppArgs b)` by
  ( `LENGTH (CL_Expr_getAppArgs b') = LENGTH (CL_Expr_getAppArgs b)` by
      metis_tac [CL_Model_getAppArgs_closeN, LENGTH_MAP] >>
    metis_tac [CL_Verify_DenoteSpine_length]) >>
  simp [CL_Model_IotaIndexPin_def] >>
  qexistsl_tac [`CL_Term_Term_instSeq ws (LENGTH ws - 1) fa`,
    `MAP (\t. CL_Term_Term_instSeq ws (LENGTH ws - 1) t) vs`] >>
  conj_tac >- fs [CL_Model_instSeqAV_mkAppN] >>
  conj_tac >- (simp [] >> decide_tac) >>
  rpt strip_tac >> `LENGTH Ps + i < LENGTH vs` by decide_tac >>
  simp [CL_Model_getD_of_lt, EL_MAP, CL_Model_interp_instSeq, CL_Model_chain_def] >>
  qpat_assum `CL_SetTheory L` (fn law =>
    qpat_assum `LENGTH ws = _` (fn len =>
      PURE_ONCE_REWRITE_TAC [REWRITE_RULE [len] (Q.SPEC `ws:CL_Term_Term list` (MATCH_MP CL_Model_interp_instSeq law))])) >>
  simp [CL_Model_chain_def] >>
  irule ruleEq_paired_index >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`a`,`b`,`b'`,`env`,`phi`,`ps`,`rho`,`xs`] >> simp [] >>
  `LENGTH Ps + i = i + LENGTH Ps` by decide_tac >>
  `rP + i = i + rP` by decide_tac >>
  qpat_assum `!j. _ ==> CL_Denotes _ _ _ _ _ (CL_Expr_instantiateLift _ _ _) _`
    (qspec_then `i` mp_tac) >>
  qpat_assum `LENGTH Ps + i = i + LENGTH Ps` (fn h => PURE_ONCE_REWRITE_TAC [h]) >>
  qpat_assum `rP + i = i + rP` (fn h => PURE_ONCE_REWRITE_TAC [h]) >>
  PROVE_TAC []
QED
Theorem ruleEq_rhs_read[local]:
  !L a env phi (rho:num -> 'V) sigma e t X.
    CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\
    ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
    CL_Verify_denote a env phi 0 e = SOME t /\
    CL_Denotes L (CL_Model_cvalOf L a) env phi rho e X ==>
    X = CL_Semantics_interp L sigma t
Proof
  rpt gen_tac >> strip_tac >>
  `CL_Verify_denoteClosed a env phi e = SOME t` by simp [CL_Verify_denoteClosed_def] >>
  `CL_Term_Term_bvarsBelow 0 t` by metis_tac [CL_Verify_denote_closed, CL_Term_Term_Closed_def] >>
  `CL_Expr_fvarsBelow 0 e` by metis_tac [CL_Model_fvarsBelow_zero_of_not_hasFvar] >>
  drule_all CL_Model_Denotes_of_denote >>
  disch_then (qspec_then `rho:num -> 'V` mp_tac) >>
  simp [CL_Expr_closeN_of_hasFvar] >>
  metis_tac [CL_Semantics_interp_closed, CL_Denotes_functional]
QED
Theorem ruleEq_W_pos[local]:
  !(xs:'V list) Ps fs Is (pt:'V) i.
 (i < LENGTH xs ==> CL_List_getD (xs ++ Ps ++ fs ++ Is) i pt = EL i xs) /\
 (i < LENGTH Ps ==> CL_List_getD (xs ++ Ps ++ fs ++ Is) (LENGTH xs + i) pt = EL i Ps) /\
 (i < LENGTH fs ==> CL_List_getD (xs ++ Ps ++ fs ++ Is) (LENGTH xs + LENGTH Ps + i) pt = EL i fs) /\
 (i < LENGTH Is ==> CL_List_getD (xs ++ Ps ++ fs ++ Is) (LENGTH xs + LENGTH Ps + LENGTH fs + i) pt = EL i Is)
Proof
 rpt gen_tac >> rpt conj_tac >> strip_tac >> simp [CL_Model_getD_of_lt, EL_APPEND_EQN, LENGTH_APPEND]
QED

Theorem ruleEq_dclosed[local]:
  !(a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) env phi e t.
   (!n psi. CL_Term_Term_Closed (a n psi)) /\ ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
   CL_Verify_denote a env phi 0 e = SOME t ==> CL_Term_Term_bvarsBelow 0 t
Proof
 rpt strip_tac >>
  `CL_Verify_denoteClosed a env phi e = SOME t` by simp [CL_Verify_denoteClosed_def] >>
  metis_tac [CL_Verify_denote_closed, CL_Term_Term_Closed_def]
QED

Theorem ruleEq_params_read[local]:
  !(L:'V CL_SetTheory_ops) (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) env phi (rho:num -> 'V)
    (cv:CL_ConstantVal) (rl:CL_RecRule) mI rP cnP (xs:'V list) (Ps:'V list) (ps:CL_Expr list) (sigma:num -> 'V).
    CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\
    ps = CL_RecRule_iotaParams rl rP cnP /\ LENGTH ps = cnP /\ LENGTH Ps = LENGTH ps /\ LENGTH xs = rP /\
    (!i. i < LENGTH ps ==> CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho) (EL i ps) (EL i Ps)) /\
    (!i. i < LENGTH xs ==> sigma i = EL i xs) /\
    (!i. i < LENGTH Ps ==> sigma (rP + i) = EL i Ps) /\
    (!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
       CL_NestedRead (\x. CL_Expr_constsResolve env x) cv.levelParams cv.type mI rP (LENGTH pins) lvls pins) ==>
    CL_Model_RuleParamsRead L env a phi cv rP cnP (MAP CL_Level_param cv.levelParams) rl sigma
      (MAP (\i. CL_Term_Term_bvar (0 + i)) (COUNT_LIST (LENGTH xs)))
      (MAP (\i. CL_Term_Term_bvar (rP + i)) (COUNT_LIST (LENGTH Ps)))
Proof
  rpt gen_tac >> strip_tac >> simp [CL_Model_RuleParamsRead_def, LENGTH_COUNT_LIST] >> rpt strip_tac >>
  sg `CL_Semantics_interp L sigma (CL_List_getD (MAP (\i'. CL_Term_Term_bvar (i' + rP)) (COUNT_LIST cnP)) i CL_Term_instInhabitedTerm) = EL i Ps` >-
  (`i < LENGTH Ps` by simp [] >>
   simp [CL_Model_getD_of_lt, LENGTH_MAP, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, CL_Semantics_interp_bvar] >>
   metis_tac [ADD_COMM]) >>
  sg `i < LENGTH ps` >- simp [] >>
  Cases_on `rl.fire` >| [
   (
   qpat_x_assum `rl.fire = _` (fn th => assume_tac th >> simp [th]) >>
   sg `ps = MAP (\i. CL_Expr_bvar (rP - 1 - i)) (COUNT_LIST (MIN cnP rP))` >-
     (qpat_x_assum `ps = CL_RecRule_iotaParams _ _ _` (fn th => REWRITE_TAC [th]) >> simp [CL_RecRule_iotaParams_def]) >>
   `LENGTH ps = MIN cnP rP` by (qpat_x_assum `ps = MAP _ _` (fn th => REWRITE_TAC [th]) >> simp [LENGTH_MAP, LENGTH_COUNT_LIST]) >>
   `cnP <= rP` by (Cases_on `cnP <= rP` >> fs [MIN_DEF]) >>
   `EL i ps = CL_Expr_bvar (rP - 1 - i)` by (qpat_x_assum `ps = MAP _ _` (fn th => REWRITE_TAC [th]) >> simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, MIN_DEF]) >>
   qpat_x_assum `!i. i < LENGTH ps ==> CL_Denotes L _ _ _ _ _ _` (qspec_then `i` mp_tac) >> impl_tac >- simp [] >>
   qpat_x_assum `EL i ps = _` (fn th => REWRITE_TAC [th]) >> strip_tac >>
   drule CL_Model_Denotes_bvar_inv >> disch_then drule >> strip_tac >>
   `i < LENGTH xs` by simp [] >>
   simp [CL_Model_getD_of_lt, LENGTH_MAP, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, CL_Semantics_interp_bvar] >>
   `rP - (i + 1) < LENGTH xs` by decide_tac >> simp [CL_Model_consN_lt] >>
   `LENGTH xs - 1 - (rP - (i + 1)) = i` by decide_tac >> simp []),
   (rename1 `rl.fire = CL_RecRuleFire_nested lvls pins` >>
    qpat_x_assum `rl.fire = _` (fn th => assume_tac th >> simp [th]) >> strip_tac >>
    `ps = pins` by (qpat_x_assum `ps = CL_RecRule_iotaParams _ _ _` (fn th => REWRITE_TAC [th]) >> simp [CL_RecRule_iotaParams_def]) >>
    `i < LENGTH pins` by (qpat_x_assum `ps = pins` (fn th => fs [th])) >>
    qpat_x_assum `!lvls pins. _` (qspecl_then [`lvls`,`pins`] mp_tac) >> simp [] >> simp [CL_NestedRead_def] >> strip_tac >>
    first_x_assum (qspec_then `EL i pins` mp_tac) >> impl_tac >- simp [EL_MEM] >> strip_tac >>
    simp [CL_Expr_instantiateLevelParams_self, CL_Model_getD_of_lt] >> strip_tac >>
    drule CL_Model_interp_instRevChain >> disch_then (fn th => REWRITE_TAC [th]) >>
    sg `MAP (CL_Semantics_interp L sigma) (MAP (\i'. CL_Term_Term_bvar i') (COUNT_LIST rP)) = xs` >-
      (drule_then (qspecl_then [`sigma`,`0`,`xs`] mp_tac) CL_Model_map_interp_bvars >>
       impl_tac >- (rpt strip_tac >> simp [] >> qpat_x_assum `!i. i < LENGTH xs ==> sigma i = EL i xs` irule >> simp []) >>
       simp [LENGTH_COUNT_LIST] >> `LENGTH xs = rP` by simp [] >> simp []) >>
    qpat_x_assum `MAP _ _ = xs` (fn th => REWRITE_TAC [th]) >>
    drule CL_Model_pin_reading_val >>
    disch_then (qspecl_then [`a`,`env`,`phi`,`rP`,`EL i pins`,`xs`,`rho`,`EL i Ps`,`vpa`,`sigma`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp []) >>
      qpat_x_assum `!i. i < LENGTH ps ==> CL_Denotes L _ _ _ _ _ _` (qspec_then `i` mp_tac) >> impl_tac >- simp [] >>
      qpat_x_assum `ps = pins` (fn th => REWRITE_TAC [th]) >> simp []) >>
    strip_tac >> simp []),
   (
   qpat_x_assum `rl.fire = _` (fn th => assume_tac th >> simp [th]) >>
   sg `ps = MAP (\i. CL_Expr_bvar (rP - 1 - i)) (COUNT_LIST (MIN cnP rP))` >-
     (qpat_x_assum `ps = CL_RecRule_iotaParams _ _ _` (fn th => REWRITE_TAC [th]) >> simp [CL_RecRule_iotaParams_def]) >>
   `LENGTH ps = MIN cnP rP` by (qpat_x_assum `ps = MAP _ _` (fn th => REWRITE_TAC [th]) >> simp [LENGTH_MAP, LENGTH_COUNT_LIST]) >>
   `cnP <= rP` by (Cases_on `cnP <= rP` >> fs [MIN_DEF]) >>
   `EL i ps = CL_Expr_bvar (rP - 1 - i)` by (qpat_x_assum `ps = MAP _ _` (fn th => REWRITE_TAC [th]) >> simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, MIN_DEF]) >>
   qpat_x_assum `!i. i < LENGTH ps ==> CL_Denotes L _ _ _ _ _ _` (qspec_then `i` mp_tac) >> impl_tac >- simp [] >>
   qpat_x_assum `EL i ps = _` (fn th => REWRITE_TAC [th]) >> strip_tac >>
   drule CL_Model_Denotes_bvar_inv >> disch_then drule >> strip_tac >>
   `i < LENGTH xs` by simp [] >>
   simp [CL_Model_getD_of_lt, LENGTH_MAP, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, CL_Semantics_interp_bvar] >>
   `rP - (i + 1) < LENGTH xs` by decide_tac >> simp [CL_Model_consN_lt] >>
   `LENGTH xs - 1 - (rP - (i + 1)) = i` by decide_tac >> simp [])]
QED

Theorem ruleEq_rec_law[local]:
  !(L:'V CL_SetTheory_ops) env (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (blocks:'V CL_Model_LfpDatum list) phi n (cv:CL_ConstantVal) mI rP isK rules (rl:CL_RecRule).
    CL_Model_EnvModelM L env a blocks /\
    CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\ MEM rl rules ==>
    CL_Model_RecRuleLaw L env a phi n cv mI rP isK rl
Proof
  rpt gen_tac >> strip_tac >> qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  qpat_x_assum `_ /\ _` strip_assume_tac >> qpat_x_assum `!phi. CL_Model_RecRules _ _ _ phi` (qspec_then `phi` mp_tac) >>
  simp [CL_Model_RecRules_def] >> metis_tac []
QED

Theorem ruleEq_foldr_inj[local]:
  !ds es (b:CL_Expr) (c:CL_Expr).
    FOLDR CL_Expr_forallE b ds = FOLDR CL_Expr_forallE c es /\ LENGTH ds = LENGTH es ==> ds = es /\ b = c
Proof
  Induct >> Cases_on `es` >> simp [] >> rpt strip_tac >> res_tac >> gvs []
QED

Theorem ruleEq_rev_denotes[local]:
  !L cval env phi (sigma:num -> 'V) (ps:CL_Expr list) (Ps:'V list).
    LENGTH Ps = LENGTH ps /\
    (!i. i < LENGTH ps ==> CL_Denotes L cval env phi sigma (EL i ps) (EL i Ps)) ==>
    LENGTH (REVERSE Ps) = LENGTH (REVERSE ps) /\
    (!j. j < LENGTH (REVERSE ps) ==>
       CL_Denotes L cval env phi sigma (EL j (REVERSE ps)) (EL j (REVERSE Ps)))
Proof
  rpt strip_tac >> simp [LENGTH_REVERSE] >> rpt strip_tac >>
  `j < LENGTH ps` by fs [LENGTH_REVERSE] >>
  `j < LENGTH Ps` by fs [] >>
  simp [EL_REVERSE] >>
  `PRE (LENGTH ps - j) < LENGTH ps` by decide_tac >>
  first_x_assum (qspec_then `PRE (LENGTH ps - j)` mp_tac) >> simp []
QED

Theorem ruleEq_head[local]:
  !ks us (ty:CL_Expr) pdd (conclS:CL_Expr) iT usT.
    CL_Expr_instantiateLevelParams ks us ty = FOLDR CL_Expr_forallE conclS pdd /\
    CL_Expr_getAppFn (CL_Expr_piResult ty) = CL_Expr_const iT usT /\
    (!t b. conclS <> CL_Expr_forallE t b) ==>
    ?n us'. CL_Expr_getAppFn conclS = CL_Expr_const n us'
Proof
  rpt strip_tac >>
  `CL_Expr_piResult (CL_Expr_instantiateLevelParams ks us ty) = CL_Expr_instantiateLevelParams ks us (CL_Expr_piResult ty)` by simp [CL_Expr_piResult_instantiateLevelParams] >>
  `CL_Expr_piResult conclS = conclS` by (Cases_on `conclS` >> fs [CL_Expr_piResult_def]) >>
  `CL_Expr_getAppFn conclS = CL_Expr_instantiateLevelParams ks us (CL_Expr_getAppFn (CL_Expr_piResult ty))` by
    (`CL_Expr_piResult (FOLDR CL_Expr_forallE conclS pdd) = conclS` by metis_tac [CL_Model_piResult_foldr] >>
     `conclS = CL_Expr_instantiateLevelParams ks us (CL_Expr_piResult ty)` by metis_tac [] >>
     pop_assum SUBST1_TAC >> simp [CL_Expr_getAppFn_instantiateLevelParams]) >>
  pop_assum mp_tac >> asm_simp_tac std_ss [CL_Expr_instantiateLevelParams_def] >> metis_tac []
QED

Theorem ruleEq_foldl_interp[local]:
  !l (f:'V) (L:'V CL_SetTheory_ops) (sigma:num -> 'V).
    FOLDL (\r a. CL_SetTheory_app L r (CL_Semantics_interp L sigma a)) f l =
    FOLDL (CL_SetTheory_app L) f (MAP (CL_Semantics_interp L sigma) l)
Proof
  Induct >> simp []
QED

Theorem ruleEq_interp_mkAppN[local]:
  !(L:'V CL_SetTheory_ops) (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (sigma:num -> 'V) n psi args.
    CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) ==>
    CL_Semantics_interp L sigma (CL_Term_Term_mkAppN (a n psi) args) =
    FOLDL (CL_SetTheory_app L) (CL_Model_cvalOf L a n psi) (MAP (CL_Semantics_interp L sigma) args)
Proof
  rpt strip_tac >> drule CL_Semantics_interp_mkAppN >>
  disch_then (qspecl_then [`sigma`,`args`,`a n psi`] mp_tac) >> simp [ruleEq_foldl_interp] >>
  metis_tac [CL_Model_interp_cvalOf]
QED


(* ML helpers for the proof of ruleEq_core *)
fun parse_ctx (asl, g) (args : string list) =
  let val fvs = free_varsl (g :: asl) in map (fn s => Parse.parse_in_context fvs [QUOTE s]) args end;
fun spec_tac (args : string list) : tactic = fn (asl, g) =>
  let val tms = parse_ctx (asl, g) args
  in first_x_assum (fn th => mp_tac (SPECL tms th)) (asl, g) end;
fun spec_dtac (args : string list) : tactic = fn (asl, g) =>
  let val tms = parse_ctx (asl, g) args
  in disch_then (fn th => mp_tac (SPECL tms th)) (asl, g) end;
fun tstr t = let val _ = Globals.max_print_depth := ~1 val _ = set_trace "Unicode" 0 val s = term_to_string t val _ = set_trace "Unicode" 1 val _ = Globals.max_print_depth := 12 in String.concatWith " " (String.tokens Char.isSpace s) end;
fun has_sub (s : string) (t : term) = String.isSubstring s (tstr t);
fun hyp_sub (sub : string) (f : thm -> thm) : tactic =
  first_x_assum (fn th => if String.isSubstring sub (tstr (concl th)) then assume_tac (f th) else NO_TAC);
fun hyp_pred (p : term -> bool) (f : thm -> thm) : tactic =
  first_x_assum (fn th => if p (concl th) then assume_tac (f th) else NO_TAC);
fun with_hyp (p : term -> bool) (f : thm -> tactic) : tactic = fn (asl, g) =>
  case List.find p asl of SOME h => f (ASSUME h) (asl, g) | NONE => raise Fail "with_hyp: no hyp";

Theorem ruleEq_core[local]:
  !(L:'V CL_SetTheory_ops) (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (blocks:'V CL_Model_LfpDatum list)
    (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list)
    (rl:CL_RecRule) (cvj:CL_ConstantVal) cnP cnF iT
    pre rest idx body (u:CL_Level) pd ctorBody fd concl (xs:'V list) (fs:'V list)
    (ps:CL_Expr list) (ind:CL_Expr list) major fsB
    (TT:'V) (L1:'V) (R:'V) (F':'V) (Is:'V list) (Maj:'V) (Cv:'V) (Ps:'V list) (Rv:'V).
  CL_SetTheory L /\ CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a blocks /\
  CL_Model_RecRuleFit L env a phi cv mI rP rl /\
  CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  MEM rl rules /\
  CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
  CL_Expr_stripPis rP cv.type = SOME (pre,rest) /\
  CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx,body) /\
  CL_motiveLevelQ pre (mI - rP) body = SOME u /\
  CL_Expr_stripPis cnP
    (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) =
    SOME (pd,ctorBody) /\
  CL_Expr_stripPis rl.nfields (CL_Expr_instantiateLift ctorBody (REVERSE ps) 0) = SOME (fd,concl) /\
  ps = CL_RecRule_iotaParams rl rP cnP /\
  ind = DROP cnP (CL_Expr_getAppArgs concl) /\
  fsB = MAP (\j. CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields) /\
  major = CL_Expr_mkAppN (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams))
            (MAP (\x. CL_Expr_liftLooseBVars rl.nfields 0 x) ps ++ fsB) /\
  LENGTH ps = cnP /\ rP <= mI /\ LENGTH ind = mI - rP /\
  LENGTH xs = rP /\ LENGTH fs = rl.nfields /\
  (!z. CL_Model_Fits L (CL_Model_cvalOf L a) env phi rho
         (FOLDR CL_Expr_forallE z pre) xs (CL_Model_consN xs rho) z) /\
  (!z. CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
         (FOLDR CL_Expr_forallE z fd) fs (CL_Model_consN fs (CL_Model_consN xs rho)) z) /\
  CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_instantiateLift (CL_Expr_liftLooseBVars rl.nfields (mI - rP + 1) body)
       (major :: REVERSE ind) 0) TT /\
  CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_const cv.name (MAP CL_Level_param cv.levelParams)) F' /\
  LENGTH Is = LENGTH ind /\
  (!i. i < LENGTH ind ==>
     CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
       (EL i ind) (EL i Is)) /\
  CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho)) major Maj /\
  L1 = FOLDL (CL_SetTheory_app L) F' (xs ++ Is ++ [Maj]) /\
  CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
    (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams)) Cv /\
  LENGTH Ps = LENGTH ps /\
  (!i. i < LENGTH ps ==>
     CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho) (EL i ps) (EL i Ps)) /\
  Maj = FOLDL (CL_SetTheory_app L) Cv (Ps ++ fs) /\
  CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho)) rl.rhs Rv /\
  R = FOLDL (CL_SetTheory_app L) Rv (xs ++ fs) ==>
  L.Mem TT (CL_SetTheory_univ L (CL_Level_eval phi u)) /\ L.Mem L1 TT /\ L.Mem R TT /\ L1 = R
Proof
(rpt gen_tac >> strip_tac >> 
  `!n psi. CL_Term_Term_Closed (a n psi)` by fs [CL_Model_EnvModel_def] >>
  qabbrev_tac `psic = CL_Level_substFn phi cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams)` >>
  qspecl_then [`L`,`env`,`a`,`blocks`,`phi`,`cv.name`,`CL_ConstantInfo_recInfo cv mI rP isK rules`] mp_tac ruleEq_model_info >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss [CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def, CL_ConstWF_def] >> strip_tac >>
  qspecl_then [`L`,`env`,`a`,`blocks`,`psic`,`rl.ctor`,`CL_ConstantInfo_ctorInfo cvj cnP cnF iT`] mp_tac ruleEq_model_info >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss [CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def, CL_ConstWF_def] >> strip_tac >>
  qpat_x_assum `!cv' mI' rP' isK' rules'. CL_ConstantInfo_recInfo _ _ _ _ _ = _ ==> _`
    (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
  simp_tac std_ss [] >> strip_tac >>
  first_x_assum (qspec_then `rl` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
(`cv.type = FOLDR CL_Expr_forallE rest pre /\ LENGTH pre = rP` by metis_tac [CL_Model_stripPis_eq_foldr]) >>
(`rest = FOLDR CL_Expr_forallE body idx /\ LENGTH idx = mI - rP + 1` by metis_tac [CL_Model_stripPis_eq_foldr]) >>
(`CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type = FOLDR CL_Expr_forallE ctorBody pd /\ LENGTH pd = cnP` by metis_tac [CL_Model_stripPis_eq_foldr]) >>
(`CL_Expr_instantiateLift ctorBody (REVERSE ps) 0 = FOLDR CL_Expr_forallE concl fd /\ LENGTH fd = rl.nfields` by metis_tac [CL_Model_stripPis_eq_foldr]) >>
(rename1 `CL_Verify_denote a env phi 0 cv.type = SOME TVa`) >>
(rename1 `CL_Verify_denote a env psic 0 cvj.type = SOME TVja`) >>
(`~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` by simp [CL_Expr_hasFvar_instantiateLevelParams]) >>
(`CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` by simp [CL_Expr_looseBVarsBounded_instantiateLevelParams]) >>
(`CL_Verify_denote a env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param cv.levelParams) cv.type) = SOME TVa` by fs [CL_Expr_instantiateLevelParams_self]) >>
(sg `CL_Verify_denote a env phi 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) = SOME TVja` >-
    (qspecl_then [`L`,`env`,`a`,`phi`,`cvj.levelParams`,`CL_RecRule_ctorLevels rl cvj.levelParams`,`0`,`cvj.type`] mp_tac CL_Model_denotePInstLevels >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >> pop_assum (fn th => rewrite_tac [th]) >>
     qpat_x_assum `Abbrev (psic = _)` (fn th => ASSUME_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
     pop_assum (fn th1 => qpat_x_assum `CL_Verify_denote a env psic 0 cvj.type = SOME TVja` (fn th2 => ACCEPT_TAC (REWRITE_RULE [th1] th2))))) >>
(`CL_Term_Term_bvarsBelow 0 TVa` by metis_tac [ruleEq_dclosed]) >>
(`CL_Term_Term_bvarsBelow 0 TVja` by metis_tac [ruleEq_dclosed]) >>
(
  qabbrev_tac `Wl = xs ++ Ps ++ fs ++ Is` >>
  qabbrev_tac `sigma = (\i. CL_List_getD Wl i (CL_SetTheory_pt L))` >>
  qabbrev_tac `xsT = MAP (\i. CL_Term_Term_bvar (0 + i)) (COUNT_LIST (LENGTH xs))` >>
  qabbrev_tac `psT = MAP (\i. CL_Term_Term_bvar (rP + i)) (COUNT_LIST (LENGTH Ps))` >>
  qabbrev_tac `fsT = MAP (\i. CL_Term_Term_bvar (rP + cnP + i)) (COUNT_LIST (LENGTH fs))` >>
  qabbrev_tac `isT = MAP (\i. CL_Term_Term_bvar (rP + cnP + rl.nfields + i)) (COUNT_LIST (LENGTH Is))` >>
  sg `!i. i < LENGTH xs ==> sigma i = EL i xs` >-
    (rpt strip_tac >> fs [markerTheory.Abbrev_def] >>
     mp_tac (Q.SPECL [`xs`,`Ps`,`fs`,`Is`,`CL_SetTheory_pt L`,`i`] ruleEq_W_pos) >> simp [])) >>
(
  sg `!i. i < LENGTH Ps ==> sigma (rP + i) = EL i Ps` >-
    (rpt strip_tac >> gvs [markerTheory.Abbrev_def] >>
     mp_tac (Q.SPECL [`xs`,`Ps`,`fs`,`Is`,`CL_SetTheory_pt L`,`i`] ruleEq_W_pos) >> simp [])) >>
(
  sg `!i. i < LENGTH fs ==> sigma (rP + cnP + i) = EL i fs` >-
    (rpt strip_tac >> gvs [markerTheory.Abbrev_def] >>
     mp_tac (Q.SPECL [`xs`,`Ps`,`fs`,`Is`,`CL_SetTheory_pt L`,`i`] ruleEq_W_pos) >> simp [])) >>
(
  sg `!i. i < LENGTH Is ==> sigma (rP + cnP + rl.nfields + i) = EL i Is` >-
    (rpt strip_tac >> gvs [markerTheory.Abbrev_def] >>
     mp_tac (Q.SPECL [`xs`,`Ps`,`fs`,`Is`,`CL_SetTheory_pt L`,`i`] ruleEq_W_pos) >> simp [])) >>
(
  sg `MAP (CL_Semantics_interp L sigma) xsT = xs` >-
    (drule_then (qspecl_then [`sigma`,`0`,`xs`] mp_tac) CL_Model_map_interp_bvars >>
     impl_tac >- (rpt strip_tac >> simp [] >> qpat_x_assum `!i. i < LENGTH xs ==> sigma i = EL i xs` irule >> simp []) >>
     strip_tac >> qunabbrev_tac `xsT` >> first_assum ACCEPT_TAC)) >>
(
  sg `MAP (CL_Semantics_interp L sigma) psT = Ps` >-
    (drule_then (qspecl_then [`sigma`,`rP`,`Ps`] mp_tac) CL_Model_map_interp_bvars >>
     impl_tac >- (rpt strip_tac >> first_x_assum irule >> simp []) >>
     strip_tac >> qunabbrev_tac `psT` >> first_assum ACCEPT_TAC)) >>
(
  sg `MAP (CL_Semantics_interp L sigma) fsT = fs` >-
    (drule_then (qspecl_then [`sigma`,`rP + cnP`,`fs`] mp_tac) CL_Model_map_interp_bvars >>
     impl_tac >- (rpt strip_tac >> first_x_assum irule >> simp []) >>
     strip_tac >> qunabbrev_tac `fsT` >> first_assum ACCEPT_TAC)) >>
(
  sg `MAP (CL_Semantics_interp L sigma) isT = Is` >-
    (drule_then (qspecl_then [`sigma`,`rP + cnP + rl.nfields`,`Is`] mp_tac) CL_Model_map_interp_bvars >>
     impl_tac >- (rpt strip_tac >> first_x_assum irule >> simp []) >>
     strip_tac >> qunabbrev_tac `isT` >> first_assum ACCEPT_TAC)) >>
(
  sg `?r. CL_Model_TeleFit L rho TVa xs r` >-
    (`CL_Expr_closeN 0 cv.type 0 = cv.type` by metis_tac [CL_Expr_closeN_of_hasFvar] >>
     drule CL_Model_teleFit_of_Fits >> disch_then drule >>
     disch_then (qspecl_then [`env`,`phi`,`xs`,`0`,`cv.type`,`TVa`,`rho`,`CL_Model_consN xs rho`,`rest`] mp_tac) >>
     impl_tac >-
       (rpt conj_tac >-
          first_assum ACCEPT_TAC >-
          (irule CL_Model_fvarsBelow_zero_of_not_hasFvar >> first_assum ACCEPT_TAC) >-
          first_assum ACCEPT_TAC >-
          (pop_assum SUBST1_TAC >> qpat_x_assum `cv.type = FOLDR _ _ _` SUBST1_TAC >>
           qpat_x_assum `!z. CL_Model_Fits _ _ _ _ _ (FOLDR CL_Expr_forallE z pre) _ _ z` (qspec_then `rest` ACCEPT_TAC))) >>
     strip_tac >> metis_tac [])) >>
(
  sg `!i. i < 0 ==> rho i = sigma i` >- simp []) >>
(
  sg `CL_Model_TeleFit L sigma TVa (MAP (CL_Semantics_interp L sigma) xsT) r` >-
    (qpat_x_assum `MAP _ xsT = xs` (fn th => rewrite_tac [th]) >>
     metis_tac [CL_Model_TeleFit_transfer_rest])) >>
(
  sg `CL_Model_Rules_PiChain (LENGTH xsT) TVa` >-
    (`LENGTH xsT = LENGTH xs` by (qunabbrev_tac `xsT` >> simp [LENGTH_COUNT_LIST]) >>
     pop_assum SUBST1_TAC >> metis_tac [CL_Model_Rules_piChain_of_teleFit])) >>
(
  sg `?mid. CL_Model_TeleFitPA L sigma TVa xsT mid` >-
    metis_tac [CL_Model_Rules_teleFitPA_of_teleFit]) >>
(
  sg `CL_Model_RuleParamsRead L env a phi cv rP cnP (MAP CL_Level_param cv.levelParams) rl sigma xsT psT` >-
    (qunabbrev_tac `xsT` >> qunabbrev_tac `psT` >>
     mp_tac (Q.SPECL [`L`,`a`,`env`,`phi`,`rho`,`cv`,`rl`,`mI`,`rP`,`cnP`,`xs`,`Ps`,`ps`,`sigma`] ruleEq_params_read) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >> first_assum ACCEPT_TAC)) >>
(
  sg `!x. MEM x xsT ==> CL_Semantics_WellDenoted L sigma x` >-
    (qunabbrev_tac `xsT` >> rw [MEM_MAP] >> simp [CL_Semantics_WellDenoted_def])) >>
(
  sg `!x. MEM x psT ==> CL_Semantics_WellDenoted L sigma x` >-
    (qunabbrev_tac `psT` >> rw [MEM_MAP] >> simp [CL_Semantics_WellDenoted_def])) >>
(
  sg `!x. MEM x fsT ==> CL_Semantics_WellDenoted L sigma x` >-
    (qunabbrev_tac `fsT` >> rw [MEM_MAP] >> simp [CL_Semantics_WellDenoted_def])) >>
(
  sg `!x. MEM x isT ==> CL_Semantics_WellDenoted L sigma x` >-
    (qunabbrev_tac `isT` >> rw [MEM_MAP] >> simp [CL_Semantics_WellDenoted_def])) >>
(
  sg `LENGTH (CL_RecRule_ctorLevels rl cvj.levelParams) = LENGTH cvj.levelParams /\ Cv = CL_Model_cvalOf L a rl.ctor psic` >-
    (qspecl_then [`L`,`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN fs (CL_Model_consN xs rho)`,`rl.ctor`,`CL_RecRule_ctorLevels rl cvj.levelParams`,`CL_ConstantInfo_ctorInfo cvj cnP cnF iT`,`Cv`] mp_tac ruleEq_const_val >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     simp [CL_ConstantInfo_toConstantVal_def, markerTheory.Abbrev_def])) >>
(
  qpat_x_assum `CL_Model_RecRuleFit _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleFit_def]) >>
  first_x_assum (qspec_then `MAP CL_Level_param cv.levelParams` mp_tac) >> impl_tac >- simp [] >>
  disch_then (qspec_then `TVa` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_RecRule_ctorLevels rl cvj.levelParams` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (qspecl_then [`phi`,`rl`,`cnP`,`cv.levelParams`,`cvj.levelParams`,`rP`] ACCEPT_TAC CL_Model_substFn_ctorLevels) >>
  disch_then (qspec_then `TVja` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC) >>
(
  disch_then (qspecl_then [`sigma`,`xsT`,`psT`,`mid`] mp_tac) >>
  impl_tac >- (qunabbrev_tac `xsT` >> simp [LENGTH_COUNT_LIST]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac) >>
(
  sg `CL_Model_RecRuleLaw L env a phi cv.name cv mI rP isK rl` >- metis_tac [ruleEq_rec_law]) >>
(
  qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleLaw_def])) >>
(
  sg `IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj.type)` >-
    (qpat_x_assum `CL_Model_RecRuleExtra _ _ _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_RecRuleExtra_def]) >>
     disch_then (qspec_then `MAP CL_Level_param cv.levelParams` mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspec_then `TVa` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> first_x_assum (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac)) >>
(
  sg `?fdS conclS. CL_Expr_stripPis rl.nfields ctorBody = SOME (fdS, conclS)` >-
    (qspecl_then [`cvj.levelParams`,`CL_RecRule_ctorLevels rl cvj.levelParams`,`cnP + rl.nfields`,`cvj.type`] mp_tac CL_Expr_stripPis_instantiateLevelParams_isSome >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ _` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `LENGTH pd = cnP` (fn th => REWRITE_TAC [SYM th]) >>
     REWRITE_TAC [CL_Model_stripPis_foldr_add] >> strip_tac >>
     Cases_on `CL_Expr_stripPis rl.nfields ctorBody` >> fs [] >> PairCases_on `x` >> metis_tac [])) >>
(
  `ctorBody = FOLDR CL_Expr_forallE conclS fdS /\ LENGTH fdS = rl.nfields` by metis_tac [CL_Model_stripPis_eq_foldr]) >>
(
  qspecl_then [`REVERSE ps`,`fdS`,`conclS`,`0`] strip_assume_tac CL_Model_instantiateLift_foldr) >>
(
  sg `fd = ds' /\ concl = CL_Expr_instantiateLift conclS (REVERSE ps) rl.nfields` >-
    (qspecl_then [`fd`,`ds'`,`concl`,`CL_Expr_instantiateLift conclS (REVERSE ps) (0 + LENGTH fdS)`] mp_tac ruleEq_foldr_inj >>
     impl_tac >- (conj_tac >- metis_tac [] >- simp []) >>
     strip_tac >> simp [])) >>
(
  sg `CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
        (CL_Expr_instantiateLift (FOLDR CL_Expr_forallE conclS fdS) (REVERSE ps) 0) fs
        (CL_Model_consN fs (CL_Model_consN xs rho)) concl` >-
    (qpat_x_assum `ctorBody = _` (fn th => qpat_x_assum `CL_Expr_instantiateLift ctorBody _ _ = _` (fn th2 => REWRITE_TAC [REWRITE_RULE [th] th2])) >>
     first_x_assum (qspec_then `concl` mp_tac) >> simp [])) >>
(
  qspecl_then [`L`,`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN xs rho`,`ps`,`Ps`] mp_tac ruleEq_rev_denotes >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  drule CL_Model_Fits_instantiateLift_inv >>
  disch_then (qspecl_then [`CL_Model_cvalOf L a`,`env`,`phi`,`REVERSE ps`,`REVERSE Ps`,`CL_Model_consN xs rho`,`fdS`,`conclS`,`fs`,`0`,`CL_Model_consN xs rho`,`CL_Model_consN fs (CL_Model_consN xs rho)`,`concl`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp []) >>
  strip_tac) >>
(
  qpat_x_assum `ctorBody = _` SUBST_ALL_TAC >>
  qpat_x_assum `fd = ds'` SUBST_ALL_TAC >>
  qpat_x_assum `concl = _` SUBST_ALL_TAC >>
  qpat_x_assum `CL_Model_Fits _ _ _ _ (CL_Model_insAt 0 _ _) _ _ _ _` (assume_tac o REWRITE_RULE [CL_Model_insAt_zero_reverse])) >>
(
  sg `~CL_Expr_hasFvar (FOLDR CL_Expr_forallE conclS fdS)` >-
    (qpat_x_assum `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams _ _ cvj.type)` mp_tac >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = _` (fn th => REWRITE_TAC [th]) >>
     metis_tac [CL_Model_hasFvar_foldr_body])) >>
(
  qspecl_then [`a`,`env`,`phi`,`cnP`,`0`,`CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type`,`TVja`,`pd`,`FOLDR CL_Expr_forallE conclS fdS`] mp_tac CL_Model_denote_peelStrip >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (irule CL_Model_fvarsBelow_zero_of_not_hasFvar >> first_assum ACCEPT_TAC) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac) >>
(
  sg `CL_Expr_closeN cnP b' 0 = FOLDR CL_Expr_forallE conclS fdS` >-
    (qpat_x_assum `CL_Expr_closeN (0 + cnP) _ _ = _` (fn th => REWRITE_TAC [REWRITE_RULE [ADD_CLAUSES] th]) >>
     metis_tac [CL_Expr_closeN_of_hasFvar])) >>
(
  qpat_x_assum `CL_Verify_denote a env phi (0 + cnP) b' = SOME R'` (assume_tac o REWRITE_RULE [ADD_CLAUSES]) >>
  qpat_x_assum `CL_Expr_fvarsBelow (0 + cnP) b'` (assume_tac o REWRITE_RULE [ADD_CLAUSES]) >>
  qpat_assum `CL_Expr_closeN cnP b' 0 = _` (fn hcb =>
    qpat_assum `CL_Model_Fits _ _ _ _ _ (FOLDR CL_Expr_forallE conclS fdS) fs _ conclS` (assume_tac o REWRITE_RULE [GSYM hcb]))) >>
(
  sg `?restF. CL_Model_TeleFit L (CL_Model_consN Ps (CL_Model_consN xs rho)) R' fs restF` >-
    metis_tac [CL_Model_teleFit_of_Fits]) >>
(
  sg `CL_Term_Term_bvarsBelow cnP R'` >-
    (qspecl_then [`cnP`,`TVja`,`Gamma`,`R'`] mp_tac CL_Model_PiTeleAV_bvarsBelow_rest >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `0` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     simp [])) >>
(
  sg `!i. i < cnP ==> CL_Model_consN Ps (CL_Model_consN xs rho) i = CL_Model_consN Ps sigma i` >-
    (rpt strip_tac >> `i < LENGTH Ps` by simp [] >> simp [CL_Model_consN_lt])) >>
(
  sg `CL_Model_TeleFit L (CL_Model_consN Ps sigma) R' fs restF` >-
    metis_tac [CL_Model_TeleFit_transfer_rest]) >>
(
  sg `?r. CL_Model_TeleFitPA L sigma TVja psT r` >-
    (qpat_x_assum `!fs restF. LENGTH fs = _ ==> CL_Model_TeleSkipFit _ _ _ _ _ _ ==> _` (qspecl_then [`fs`,`restF`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >-
       (qpat_x_assum `MAP _ psT = Ps` (fn th => REWRITE_TAC [th]) >>
        drule CL_Model_teleSkipFit_of_piTele >> disch_then drule >>
        disch_then (qspecl_then [`Ps`,`fs`,`sigma`,`restF`] mp_tac) >>
        impl_tac >- (conj_tac >- simp [] >- first_assum ACCEPT_TAC) >>
        strip_tac) >>
     strip_tac >> metis_tac [])) >>
(
  sg `LENGTH psT = cnP` >- (qunabbrev_tac `psT` >> simp [LENGTH_COUNT_LIST])) >>
(
  sg `IS_SOME (CL_Expr_stripPis cnP (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type))` >- simp []) >>
(
  sg `CL_Model_Rules_PiChain (LENGTH psT) TVja` >-
    (qpat_x_assum `LENGTH psT = cnP` (fn th => REWRITE_TAC [th]) >> metis_tac [CL_Model_Rules_piChain_of_stripPis])) >>
(
  sg `CL_Model_TeleFit L sigma TVja Ps (CL_Semantics_interp L sigma r')` >-
    (drule CL_Model_Rules_teleFit_of_teleFitPA >>
     disch_then (qspecl_then [`sigma`,`TVja`,`psT`,`r'`] mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `MAP _ psT = Ps` (fn th => REWRITE_TAC [th]) >> simp [])) >>
(
  sg `!i. i < 0 ==> sigma i = CL_Model_consN xs rho i` >- simp []) >>
(
  sg `CL_Model_TeleFit L (CL_Model_consN xs rho) TVja Ps (CL_Semantics_interp L sigma r')` >-
    metis_tac [CL_Model_TeleFit_transfer_rest]) >>
(
  sg `CL_Expr_fvarsBelow 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` >-
    (irule CL_Model_fvarsBelow_zero_of_not_hasFvar >> first_assum ACCEPT_TAC)) >>
(
  sg `IS_SOME (CL_Expr_stripPis (LENGTH Ps) (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type))` >-
    (`LENGTH Ps = cnP` by simp [] >> pop_assum (fn th => REWRITE_TAC [th]) >> first_assum ACCEPT_TAC)) >>
(
  sg `?rhoP RP. CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
        (CL_Expr_closeN 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) 0) Ps rhoP RP /\
        CL_Denotes L (CL_Model_cvalOf L a) env phi rhoP RP (CL_Semantics_interp L sigma r')` >-
    metis_tac [CL_Model_Fits_of_teleFit]) >>
(
  sg `CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
        (FOLDR CL_Expr_forallE (FOLDR CL_Expr_forallE conclS fdS) pd) Ps rhoP RP` >-
    (qpat_x_assum `CL_Model_Fits _ _ _ _ _ (CL_Expr_closeN 0 _ 0) Ps _ _` mp_tac >>
     `CL_Expr_closeN 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) 0 = CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type` by metis_tac [CL_Expr_closeN_of_hasFvar] >>
     pop_assum (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ _` (fn th => REWRITE_TAC [th]))) >>
(
  sg `RP = FOLDR CL_Expr_forallE conclS fdS /\ rhoP = CL_Model_consN Ps (CL_Model_consN xs rho)` >-
    (qspec_then `L` mp_tac CL_Model_Fits_foldr_prefix >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN xs rho`,`rhoP`,`FOLDR CL_Expr_forallE (FOLDR CL_Expr_forallE conclS fdS) pd`,`RP`,`Ps`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`pd`,`FOLDR CL_Expr_forallE conclS fdS`] mp_tac) >>
     impl_tac >- REFL_TAC >>
     impl_tac >- simp [] >>
     strip_tac >>
     `LENGTH Ps = LENGTH pd` by simp [] >>
     fs [DROP_LENGTH_NIL])) >>
(
  qpat_x_assum `RP = _` SUBST_ALL_TAC >> qpat_x_assum `rhoP = _` SUBST_ALL_TAC) >>
(
  sg `CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
        (FOLDR CL_Expr_forallE (FOLDR CL_Expr_forallE conclS fdS) pd) (Ps ++ fs)
        (CL_Model_insAt (0 + LENGTH fdS) (REVERSE Ps) (CL_Model_consN fs (CL_Model_consN xs rho))) conclS` >-
    metis_tac [CL_Model_Fits_append]) >>
(
  sg `CL_Model_Fits L (CL_Model_cvalOf L a) env phi (CL_Model_consN xs rho)
        (CL_Expr_closeN 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) 0) (Ps ++ fs)
        (CL_Model_insAt (0 + LENGTH fdS) (REVERSE Ps) (CL_Model_consN fs (CL_Model_consN xs rho))) conclS` >-
    (`CL_Expr_closeN 0 (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) 0 = CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type` by metis_tac [CL_Expr_closeN_of_hasFvar] >>
     pop_assum (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ _` (fn th => REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC)) >>
(
  sg `?restC0. CL_Model_TeleFit L (CL_Model_consN xs rho) TVja (Ps ++ fs) restC0` >-
    metis_tac [CL_Model_teleFit_of_Fits]) >>
(
  sg `!i. i < 0 ==> CL_Model_consN xs rho i = sigma i` >- simp []) >>
(
  sg `CL_Model_TeleFit L sigma TVja (Ps ++ fs) restC0` >- metis_tac [CL_Model_TeleFit_transfer_rest]) >>
(
  sg `MAP (CL_Semantics_interp L sigma) (psT ++ fsT) = Ps ++ fs` >-
    (qpat_x_assum `MAP _ psT = Ps` (fn th1 => qpat_x_assum `MAP _ fsT = fs` (fn th2 => REWRITE_TAC [MAP_APPEND, th1, th2])))) >>
(
  sg `IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type))` >-
    (qspecl_then [`cvj.levelParams`,`CL_RecRule_ctorLevels rl cvj.levelParams`,`cnP + rl.nfields`,`cvj.type`] mp_tac CL_Expr_stripPis_instantiateLevelParams_isSome >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac)) >>
(
  sg `LENGTH (psT ++ fsT) = cnP + rl.nfields` >-
    (simp_tac (srw_ss()) [LENGTH_APPEND] >> qunabbrev_tac `fsT` >> simp [LENGTH_COUNT_LIST])) >>
(
  sg `CL_Model_Rules_PiChain (LENGTH (psT ++ fsT)) TVja` >-
    (qpat_x_assum `LENGTH (psT ++ fsT) = _` (fn th => REWRITE_TAC [th]) >> metis_tac [CL_Model_Rules_piChain_of_stripPis])) >>
(
  sg `?restC. CL_Model_TeleFitPA L sigma TVja (psT ++ fsT) restC` >-
    (qpat_x_assum `MAP _ (psT ++ fsT) = _` (fn th => qpat_x_assum `CL_Model_TeleFit L sigma TVja (Ps ++ fs) restC0` (fn th2 =>
       assume_tac (REWRITE_RULE [GSYM th] th2))) >>
     metis_tac [CL_Model_Rules_teleFitPA_of_teleFit])) >>
(
  sg `CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type = FOLDR CL_Expr_forallE conclS (pd ++ fdS)` >-
    (REWRITE_TAC [FOLDR_APPEND] >> first_assum ACCEPT_TAC)) >>
(
  sg `~CL_Expr_hasFvar conclS` >-
    (qpat_x_assum `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams _ _ cvj.type)` mp_tac >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ (pd ++ fdS)` (fn th => REWRITE_TAC [th]) >>
     metis_tac [CL_Model_hasFvar_foldr_body])) >>
(
  sg `CL_Expr_looseBVarsBounded (cnP + rl.nfields) conclS` >-
    (qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams _ _ cvj.type)` mp_tac >>
     qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ (pd ++ fdS)` (fn th => REWRITE_TAC [th]) >>
     strip_tac >> drule CL_Model_looseBVarsBounded_foldr_body >>
     simp [LENGTH_APPEND])) >>
(
  sg `mI - rP <> 0 ==> ?n us'. CL_Expr_getAppFn conclS = CL_Expr_const n us'` >-
    (strip_tac >>
     sg `?usT. CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const iT usT` >-
       (qpat_x_assum `CL_CtorWF (CL_ConstantInfo_ctorInfo _ _ _ _)` (mp_tac o REWRITE_RULE [CL_CtorWF_def]) >>
        disch_then (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >> simp []) >>
     qspecl_then [`cvj.levelParams`,`CL_RecRule_ctorLevels rl cvj.levelParams`,`cvj.type`,`pd ++ fdS`,`conclS`,`iT`,`usT`] mp_tac ruleEq_head >>
     impl_tac >-
       (rpt conj_tac >-
          first_assum ACCEPT_TAC >-
          first_assum ACCEPT_TAC >-
          (rpt strip_tac >>
           qpat_x_assum `ind = _` mp_tac >> qpat_x_assum `conclS = _` SUBST_ALL_TAC >>
           simp [CL_Expr_instantiateLift_def, CL_Expr_getAppArgs_def] >>
           qpat_x_assum `LENGTH ind = _` mp_tac >> Cases_on `ind` >> simp [])) >>
     strip_tac >> metis_tac [])) >>
(
  sg `LENGTH Ps = cnP /\ LENGTH fs = rl.nfields` >- simp []) >>
(
  sg `CL_Expr_stripPis (cnP + rl.nfields) (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) = SOME (pd ++ fdS, conclS)` >-
    (qpat_x_assum `CL_Expr_instantiateLevelParams _ _ cvj.type = FOLDR _ _ (pd ++ fdS)` (fn th => REWRITE_TAC [th]) >>
     qspecl_then [`pd ++ fdS`,`conclS`] mp_tac CL_Model_stripPis_foldr >>
     `LENGTH (pd ++ fdS) = cnP + rl.nfields` by simp [LENGTH_APPEND] >> pop_assum (fn th => REWRITE_TAC [th]) >> simp [])) >>
(
  qspecl_then [`a`,`env`,`phi`,`cnP + rl.nfields`,`0`,`CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type`,`TVja`,`pd ++ fdS`,`conclS`] mp_tac CL_Model_denote_peelStrip >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (irule CL_Model_fvarsBelow_zero_of_not_hasFvar >> first_assum ACCEPT_TAC) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac) >>
(
  qpat_x_assum `CL_Verify_denote a env phi (0 + _) b'' = SOME R''` (assume_tac o REWRITE_RULE [ADD_CLAUSES]) >>
  qpat_x_assum `CL_Expr_fvarsBelow (0 + _) b''` (assume_tac o REWRITE_RULE [ADD_CLAUSES]) >>
  qpat_x_assum `CL_Expr_closeN (0 + _) b'' 0 = _` (assume_tac o REWRITE_RULE [ADD_CLAUSES])) >>
(
  sg `CL_Expr_closeN (cnP + rl.nfields) b'' 0 = conclS` >-
    (qpat_x_assum `CL_Expr_closeN (cnP + rl.nfields) b'' 0 = CL_Expr_closeN 0 conclS _` (fn th => REWRITE_TAC [th]) >>
     metis_tac [CL_Expr_closeN_of_hasFvar])) >>
(
  sg `mI - rP <> 0 ==> LENGTH (CL_Expr_getAppArgs conclS) = cnP + (mI - rP) /\
      ind = DROP cnP (MAP (\x. CL_Expr_instantiateLift x (REVERSE ps) rl.nfields) (CL_Expr_getAppArgs conclS))` >-
    (strip_tac >>
     qpat_x_assum `mI - rP <> 0 ==> ?n us'. _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     sg `CL_Expr_getAppArgs (CL_Expr_instantiateLift conclS (REVERSE ps) rl.nfields) = MAP (\x. CL_Expr_instantiateLift x (REVERSE ps) rl.nfields) (CL_Expr_getAppArgs conclS)` >-
       (qspecl_then [`REVERSE ps`,`rl.nfields`,`conclS`] mp_tac CL_Model_getAppArgs_instantiateLift >>
        impl_tac >- metis_tac [] >> simp []) >>
     qpat_x_assum `ind = DROP _ _` (fn hi => qpat_assum `LENGTH fdS = _` (fn hl =>
       qpat_assum `CL_Expr_getAppArgs (CL_Expr_instantiateLift _ _ _) = MAP _ _` (fn hm =>
         assume_tac (REWRITE_RULE [hm] (REWRITE_RULE [ADD_CLAUSES, hl] hi))))) >>
     conj_tac >-
       (qpat_assum `ind = DROP cnP (MAP _ _)` (fn th => qpat_assum `LENGTH ind = mI - rP` (fn th2 =>
          mp_tac (REWRITE_RULE [th, LENGTH_DROP, LENGTH_MAP] th2))) >> decide_tac) >-
       first_assum ACCEPT_TAC)) >>
(
  sg `!i. i < mI - rP ==> CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN fs (CL_Model_consN xs rho))
        (CL_Expr_instantiateLift (EL (cnP + i) (CL_Expr_getAppArgs conclS)) (REVERSE ps) rl.nfields)
        (CL_Semantics_interp L sigma (CL_List_getD (xsT ++ isT) (rP + i) CL_Term_instInhabitedTerm))` >-
    (rpt strip_tac >>
     `mI - rP <> 0` by decide_tac >>
     qpat_x_assum `mI - rP <> 0 ==> _ /\ _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     sg `EL i ind = CL_Expr_instantiateLift (EL (cnP + i) (CL_Expr_getAppArgs conclS)) (REVERSE ps) rl.nfields` >-
       (qpat_assum `ind = DROP cnP (MAP _ _)` (fn th => REWRITE_TAC [th]) >>
        `cnP + i < LENGTH (CL_Expr_getAppArgs conclS)` by decide_tac >>
        simp [EL_DROP, EL_MAP, LENGTH_MAP]) >>
     sg `CL_Semantics_interp L sigma (CL_List_getD (xsT ++ isT) (rP + i) CL_Term_instInhabitedTerm) = EL i Is` >-
       (`i < LENGTH Is` by simp [] >>
        `LENGTH xsT = rP` by (qunabbrev_tac `xsT` >> simp [LENGTH_COUNT_LIST]) >>
        `LENGTH isT = LENGTH Is` by (qunabbrev_tac `isT` >> simp [LENGTH_COUNT_LIST]) >>
        `rP + i < LENGTH (xsT ++ isT)` by simp [LENGTH_APPEND] >>
        asm_simp_tac (srw_ss()) [CL_Model_getD_of_lt, EL_APPEND_EQN] >>
        `~(rP + i < rP)` by decide_tac >> simp_tac (srw_ss()) [] >> qunabbrev_tac `isT` >>
        simp [EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, CL_Semantics_interp_bvar] >>
        qpat_x_assum `!i. i < LENGTH Is ==> sigma _ = _` (qspec_then `i` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        `rP + cnP + rl.nfields + i = cnP + (i + (rP + rl.nfields))` by decide_tac >> pop_assum (fn th => REWRITE_TAC [th]) >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `CL_Semantics_interp L sigma (CL_List_getD _ _ _) = EL i Is` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `EL i ind = _` (fn th => REWRITE_TAC [GSYM th]) >>
     qpat_x_assum `!i. i < LENGTH ind ==> CL_Denotes _ _ _ _ _ _ _` (qspec_then `i` mp_tac) >>
     impl_tac >- simp [] >> strip_tac)) >>
(
  sg `CL_Model_IotaIndexPin L sigma restC cnP mI rP (xsT ++ isT)` >-
    (qpat_assum `LENGTH Ps = cnP` (fn hPs => qpat_assum `LENGTH fs = _` (fn hfs =>
       qspecl_then [`L`,`a`,`env`,`phi`,`rho`,`sigma`,`xs`,`fs`,`ps`,`Ps`,`TVja`,`b''`,`conclS`,`R''`,`Gamma'`,`psT ++ fsT`,`restC`,`xsT ++ isT`,`rP`,`mI`]
         (mp_tac o REWRITE_RULE [hPs, hfs]) ruleEq_pin_of_peel)) >>
     impl_tac >-
       (rpt conj_tac >>
        TRY (first_assum ACCEPT_TAC) >>
        (Cases_on `mI - rP = 0` >- (disj1_tac >> decide_tac) >> disj2_tac >>
         qpat_x_assum `mI - rP <> 0 ==> _ /\ _` mp_tac >> impl_tac >- decide_tac >> strip_tac >> first_assum ACCEPT_TAC)) >>
     strip_tac)) >>
(
  sg `LENGTH isT = mI - rP` >- (qunabbrev_tac `isT` >> simp [LENGTH_COUNT_LIST])) >>
(
  sg `LENGTH fsT = rl.nfields` >- (qunabbrev_tac `fsT` >> simp [LENGTH_COUNT_LIST])) >>
(
  qpat_x_assum `!fs is restC. LENGTH fs = _ ==> LENGTH is = _ ==> _` (qspecl_then [`fsT`,`isT`,`restC`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
(
  sg `L.Mem (CL_Semantics_interp L sigma restR) (CL_SetTheory_univ L (CL_Level_eval phi u))` >-
    (qpat_x_assum `!pre idx rest body u. _` (qspecl_then [`pre`,`idx`,`rest`,`body`,`u`] mp_tac) >>
     impl_tac >- (REWRITE_TAC [CL_Expr_instantiateLevelParams_self] >> first_assum ACCEPT_TAC) >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac)) >>
(
  sg `CL_Semantics_interp L sigma (CL_Term_Term_mkAppN (a rl.ctor (CL_Level_substFn phi cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams))) (psT ++ fsT)) = Maj` >-
    (drule_then (qspecl_then [`a`,`sigma`,`rl.ctor`,`CL_Level_substFn phi cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams)`,`psT ++ fsT`] mp_tac) ruleEq_interp_mkAppN >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `MAP _ (psT ++ fsT) = Ps ++ fs` (fn th => REWRITE_TAC [th]) >>
     strip_tac >> pop_assum (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `Maj = _` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `Cv = _` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `Abbrev (psic = _)` (fn th => REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
(qabbrev_tac `majT = CL_Term_Term_mkAppN (a rl.ctor (CL_Level_substFn phi cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams))) (psT ++ fsT)`) >>
(
  sg `MAP (CL_Semantics_interp L sigma) (xsT ++ isT ++ [majT]) = xs ++ Is ++ [Maj]` >-
    (qpat_assum `MAP _ xsT = xs` (fn th1 => qpat_assum `MAP _ isT = Is` (fn th2 =>
       qpat_assum `CL_Semantics_interp L sigma majT = Maj` (fn th3 =>
         REWRITE_TAC [MAP_APPEND, MAP, th1, th2, th3]))))) >>
(
  sg `CL_Expr_stripPis (rP + (mI - rP + 1)) cv.type = SOME (pre ++ idx, body)` >-
    (qspecl_then [`pre ++ idx`,`body`] mp_tac CL_Model_stripPis_foldr >>
     `LENGTH (pre ++ idx) = rP + (mI - rP + 1)` by simp [LENGTH_APPEND] >> pop_assum (fn th => REWRITE_TAC [th]) >>
     `cv.type = FOLDR CL_Expr_forallE body (pre ++ idx)` by simp [FOLDR_APPEND] >>
     pop_assum (fn th => REWRITE_TAC [GSYM th]) >> simp [])) >>
(
  sg `IS_SOME (CL_Expr_stripPis (rP + (mI - rP + 1)) cv.type)` >- simp []) >>
(
  sg `CL_Model_Rules_PiChain (LENGTH (xsT ++ isT ++ [majT])) TVa` >-
    (`LENGTH (xsT ++ isT ++ [majT]) = rP + (mI - rP + 1)` by (qunabbrev_tac `xsT` >> simp [LENGTH_APPEND, LENGTH_COUNT_LIST]) >>
     pop_assum (fn th => REWRITE_TAC [th]) >> metis_tac [CL_Model_Rules_piChain_of_stripPis])) >>
(
  sg `CL_Model_TeleFit L sigma TVa (xs ++ Is ++ [Maj]) (CL_Semantics_interp L sigma restR)` >-
    (drule CL_Model_Rules_teleFit_of_teleFitPA >>
     disch_then (qspecl_then [`sigma`,`TVa`,`xsT ++ isT ++ [majT]`,`restR`] mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `MAP _ (xsT ++ isT ++ [majT]) = _` (fn th => REWRITE_TAC [th]) >> simp [])) >>
(
  sg `!i. i < 0 ==> sigma i = rho i` >- simp []) >>
(
  sg `CL_Model_TeleFit L rho TVa (xs ++ Is ++ [Maj]) (CL_Semantics_interp L sigma restR)` >-
    metis_tac [CL_Model_TeleFit_transfer_rest]) >>
(
  sg `IS_SOME (CL_Expr_stripPis (LENGTH (xs ++ Is ++ [Maj])) cv.type)` >-
    (`LENGTH (xs ++ Is ++ [Maj]) = rP + (mI - rP + 1)` by simp [LENGTH_APPEND] >>
     pop_assum (fn th => REWRITE_TAC [th]) >> first_assum ACCEPT_TAC)) >>
(
  sg `CL_Expr_fvarsBelow 0 cv.type` >- (irule CL_Model_fvarsBelow_zero_of_not_hasFvar >> first_assum ACCEPT_TAC)) >>
(
  sg `?rhoR RR. CL_Model_Fits L (CL_Model_cvalOf L a) env phi rho (CL_Expr_closeN 0 cv.type 0) (xs ++ Is ++ [Maj]) rhoR RR /\
         CL_Denotes L (CL_Model_cvalOf L a) env phi rhoR RR (CL_Semantics_interp L sigma restR)` >-
    metis_tac [CL_Model_Fits_of_teleFit]) >>
(
  sg `CL_Model_Fits L (CL_Model_cvalOf L a) env phi rho (FOLDR CL_Expr_forallE body (pre ++ idx)) (xs ++ Is ++ [Maj]) rhoR RR` >-
    (qpat_x_assum `CL_Model_Fits _ _ _ _ _ (CL_Expr_closeN 0 cv.type 0) _ _ _` mp_tac >>
     `CL_Expr_closeN 0 cv.type 0 = cv.type` by metis_tac [CL_Expr_closeN_of_hasFvar] >>
     pop_assum (fn th => REWRITE_TAC [th]) >>
     `cv.type = FOLDR CL_Expr_forallE body (pre ++ idx)` by simp [FOLDR_APPEND] >>
     pop_assum (fn th => REWRITE_TAC [GSYM th]))) >>
(
  sg `RR = body /\ rhoR = CL_Model_consN (xs ++ Is ++ [Maj]) rho` >-
    (qspec_then `L` mp_tac CL_Model_Fits_foldr_prefix >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`CL_Model_cvalOf L a`,`env`,`phi`,`rho`,`rhoR`,`FOLDR CL_Expr_forallE body (pre ++ idx)`,`RR`,`xs ++ Is ++ [Maj]`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`pre ++ idx`,`body`] mp_tac) >>
     impl_tac >- REFL_TAC >>
     impl_tac >- simp [LENGTH_APPEND] >>
     strip_tac >>
     `LENGTH (xs ++ Is ++ [Maj]) = LENGTH (pre ++ idx)` by simp [LENGTH_APPEND] >>
     qpat_assum `LENGTH (xs ++ Is ++ [Maj]) = LENGTH (pre ++ idx)` (fn hl => qpat_x_assum `RR = _` (fn hr => ASSUME_TAC (REWRITE_RULE [hl, DROP_LENGTH_NIL, FOLDR] hr))) >>
     conj_tac >> first_assum ACCEPT_TAC)) >>
(
  qpat_x_assum `RR = _` SUBST_ALL_TAC >> qpat_x_assum `rhoR = _` SUBST_ALL_TAC) >>
(
  sg `LENGTH (Maj :: REVERSE Is) = mI - rP + 1` >- simp []) >>
(
  qspecl_then [`L`,`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN fs (CL_Model_consN xs rho)`,`ind`,`Is`] mp_tac ruleEq_rev_denotes >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC) >> strip_tac) >>
(
  sg `CL_Denotes L (CL_Model_cvalOf L a) env phi (CL_Model_consN (xs ++ Is ++ [Maj]) rho) body TT` >-
    (qspecl_then [`L`,`CL_Model_cvalOf L a`,`env`,`phi`,`rho`,`xs`,`fs`,`major :: REVERSE ind`,`Maj :: REVERSE Is`,`body`,`TT`] mp_tac ruleEq_unlift_body >>
     `LENGTH fs = rl.nfields` by simp [] >>
     qpat_assum `LENGTH (Maj :: REVERSE Is) = _` (fn h1 => qpat_assum `LENGTH fs = rl.nfields` (fn h2 => PURE_REWRITE_TAC [h1, h2])) >>
     impl_tac >-
       (rpt conj_tac >-
          first_assum ACCEPT_TAC >-
          simp [LENGTH_REVERSE] >-
          (rpt strip_tac >> Cases_on `i` >-
             (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >-
             (simp_tac (srw_ss()) [] >>
              qpat_x_assum `!j. j < LENGTH (REVERSE ind) ==> _` (qspec_then `n` mp_tac) >>
              impl_tac >- (qpat_x_assum `SUC n < _` (assume_tac o REWRITE_RULE [LENGTH]) >> decide_tac) >> strip_tac)) >-
          first_assum ACCEPT_TAC) >>
     strip_tac >> `xs ++ REVERSE (Maj :: REVERSE Is) = xs ++ Is ++ [Maj]` by simp_tac (srw_ss()) [REVERSE_DEF, REVERSE_REVERSE, APPEND_ASSOC] >>
     qpat_x_assum `xs ++ REVERSE _ = _` (fn th => qpat_x_assum `CL_Denotes _ _ _ _ _ body TT` (fn th2 => ACCEPT_TAC (REWRITE_RULE [th] th2))))) >>
(
  sg `TT = CL_Semantics_interp L sigma restR` >-
    (qspec_then `L` mp_tac CL_Denotes_functional >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN (xs ++ Is ++ [Maj]) rho`,`body`,`TT`,`CL_Semantics_interp L sigma restR`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac)) >>
(
  sg `F' = CL_Model_cvalOf L a cv.name phi` >-
    (qspecl_then [`L`,`CL_Model_cvalOf L a`,`env`,`phi`,`CL_Model_consN fs (CL_Model_consN xs rho)`,`cv.name`,`MAP CL_Level_param cv.levelParams`,`CL_ConstantInfo_recInfo cv mI rP isK rules`,`F'`] mp_tac ruleEq_const_val >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     simp [CL_ConstantInfo_toConstantVal_def, CL_Level_substFn_param_self])) >>
(
  sg `L.Mem (CL_Model_cvalOf L a cv.name phi) (CL_Semantics_interp L sigma TVa)` >-
    (qpat_x_assum `!rho. L.Mem (CL_Semantics_interp L rho (a cv.name phi)) _` (qspec_then `sigma` mp_tac) >>
     qspec_then `L` mp_tac CL_Model_interp_cvalOf >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `a` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`cv.name`,`phi`,`sigma`] (fn th => REWRITE_TAC [th])))) >>
(
  sg `L.Mem (FOLDL (CL_SetTheory_app L) (CL_Model_cvalOf L a cv.name phi) (xs ++ Is ++ [Maj])) (CL_Semantics_interp L sigma restR)` >-
    (qspec_then `L` mp_tac CL_Model_TeleFit_app_mem >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`sigma`,`TVa`,`xs ++ Is ++ [Maj]`,`CL_Semantics_interp L sigma restR`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `CL_Model_cvalOf L a cv.name phi` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac)) >>
(
  qpat_x_assum `!us. _ ==> ?Ra. _` (qspec_then `MAP CL_Level_param cv.levelParams` mp_tac) >>
  impl_tac >- simp [] >> strip_tac) >>
(
  spec_tac ["cvj","cnP","cnF","iT"] >> impl_tac >- first_assum ACCEPT_TAC >>
  spec_dtac ["CL_RecRule_ctorLevels rl cvj.levelParams","sigma","xsT ++ isT","psT ++ fsT","TVa","TVja","restR","restC"] >>
  impl_tac >- (qunabbrev_tac `xsT` >> simp [LENGTH_APPEND, LENGTH_COUNT_LIST] >> decide_tac) >>
  impl_tac >- (qunabbrev_tac `psT` >> qunabbrev_tac `fsT` >> simp [LENGTH_APPEND, LENGTH_COUNT_LIST]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (qspecl_then [`phi`,`rl`,`cnP`,`cv.levelParams`,`cvj.levelParams`,`rP`] ACCEPT_TAC CL_Model_substFn_ctorLevels) >>
  impl_tac >- (rpt strip_tac >> fs [MEM_APPEND] >> metis_tac []) >>
  impl_tac >- (strip_tac >> first_assum ACCEPT_TAC) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac) >>
(
  sg `LENGTH xsT = rP /\ LENGTH psT = cnP` >-
    (conj_tac >-
       (qunabbrev_tac `xsT` >> simp [LENGTH_COUNT_LIST]) >-
       (qunabbrev_tac `psT` >> simp [LENGTH_COUNT_LIST]))) >>
(
  sg `CL_Term_Term_mkAppN Ra (TAKE rP (xsT ++ isT) ++ DROP cnP (psT ++ fsT)) = CL_Term_Term_mkAppN Ra (xsT ++ fsT)` >-
    (qpat_assum `LENGTH xsT = rP` (fn h1 => qpat_assum `LENGTH psT = cnP` (fn h2 =>
       REWRITE_TAC [GSYM h1, GSYM h2, TAKE_LENGTH_APPEND, DROP_LENGTH_APPEND])))) >>
(
  sg `CL_Semantics_interp L sigma (CL_Term_Term_mkAppN Ra (xsT ++ fsT)) = FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L sigma Ra) (xs ++ fs)` >-
    (qspecl_then [`L`,`sigma`,`xsT ++ fsT`,`Ra`] mp_tac CL_Semantics_interp_mkAppN >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> pop_assum (fn th => REWRITE_TAC [th]) >>
     qpat_assum `MAP _ xsT = xs` (fn h1 => qpat_assum `MAP _ fsT = fs` (fn h2 =>
       REWRITE_TAC [ruleEq_foldl_interp, MAP_APPEND, h1, h2])))) >>
(
  sg `CL_Semantics_interp L sigma (CL_Term_Term_mkAppN (a cv.name (CL_Level_substFn phi cv.levelParams (MAP CL_Level_param cv.levelParams))) (xsT ++ isT ++ [majT])) = FOLDL (CL_SetTheory_app L) (CL_Model_cvalOf L a cv.name phi) (xs ++ Is ++ [Maj])` >-
    (qspecl_then [`L`,`a`,`sigma`,`cv.name`,`CL_Level_substFn phi cv.levelParams (MAP CL_Level_param cv.levelParams)`,`xsT ++ isT ++ [majT]`] mp_tac ruleEq_interp_mkAppN >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (fn th => REWRITE_TAC [th]) >>
     qpat_assum `MAP _ (xsT ++ isT ++ [majT]) = _` (fn h => REWRITE_TAC [CL_Level_substFn_param_self, h]))) >>
(
  with_hyp (fn t => is_imp t andalso has_sub "TAKE rP" t andalso has_sub "cv.name" t) (fn himp =>
  with_hyp (fn t => has_sub "Abbrev" t andalso has_sub "majT" t) (fn hab =>
  with_hyp (fn t => has_sub "TeleFitPA L sigma TVa (xsT ++ isT ++ [majT]) restR" t) (fn hp1 =>
  with_hyp (fn t => has_sub "TeleFitPA L sigma TVja (psT ++ fsT) restC" t andalso not (is_imp t)) (fn hp2 =>
    let val hdef = GSYM (REWRITE_RULE [markerTheory.Abbrev_def] hab)
        val th = REWRITE_RULE [hdef, APPEND_ASSOC] himp
        val c = MP (MP th (REWRITE_RULE [APPEND_ASSOC] hp1)) hp2
    in assume_tac (CONJUNCT1 c) >> assume_tac (CONJUNCT2 c) end))))) >>
(
  with_hyp (fn t => is_eq t andalso has_sub "TAKE rP" t andalso has_sub "cv.name" t andalso has_sub "interp" t) (fn heqn =>
  with_hyp (fn t => is_eq t andalso has_sub "mkAppN Ra (TAKE rP" t andalso not (has_sub "interp" t)) (fn hre =>
  with_hyp (fn t => is_eq t andalso has_sub "interp L sigma (CL_Term_Term_mkAppN Ra (xsT ++ fsT)) =" t) (fn s1 =>
  with_hyp (fn t => is_eq t andalso has_sub "CL_Model_cvalOf L a cv.name phi" t andalso has_sub "FOLDL" t andalso has_sub "mkAppN" t) (fn s2 =>
    assume_tac (REWRITE_RULE [hre, s1, s2] heqn)))))) >>
(
  qpat_assum `CL_Verify_denote a env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param cv.levelParams) rl.rhs) = SOME Ra` (assume_tac o REWRITE_RULE [CL_Expr_instantiateLevelParams_self])) >>
(
  sg `Rv = CL_Semantics_interp L sigma Ra` >-
    (qspecl_then [`L`,`a`,`env`,`phi`,`CL_Model_consN fs (CL_Model_consN xs rho)`,`sigma`,`rl.rhs`,`Ra`,`Rv`] mp_tac ruleEq_rhs_read >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> first_assum ACCEPT_TAC)) >>
(
  qpat_x_assum `TT = _` SUBST_ALL_TAC >>
  qpat_x_assum `L1 = _` SUBST_ALL_TAC >> qpat_x_assum `R = _` SUBST_ALL_TAC >>
  qpat_x_assum `F' = _` SUBST_ALL_TAC >> qpat_x_assum `Rv = _` SUBST_ALL_TAC >>
  with_hyp (fn t => is_eq t andalso has_sub "FOLDL" t andalso has_sub "CL_Model_cvalOf L a cv.name phi" t andalso has_sub "interp L sigma Ra" t andalso not (has_sub "mkAppN" t)) (fn hlr =>
  with_hyp (fn t => has_sub "CL_Model_cvalOf L a cv.name phi) (xs ++ Is ++ [Maj])" t andalso has_sub "L.Mem" t) (fn hmem =>
  with_hyp (fn t => has_sub "L.Mem (CL_Semantics_interp L sigma restR) (CL_SetTheory_univ" t) (fn hu =>
    rpt conj_tac >| [ACCEPT_TAC hu, ACCEPT_TAC hmem, (REWRITE_TAC [GSYM hlr] >> ACCEPT_TAC hmem), ACCEPT_TAC hlr]))))
QED

(* Lean: ConLeche.Model.ruleEq_sides  Model_RuleEqsSound.lean:1045 *)
Theorem CL_Model_ruleEq_sides:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          (!(rl:CL_RecRule). MEM rl rules ==> CL_Model_RecRuleFit L env (FST m) phi cv mI rP rl)) ==>
       (!(e:CL_Expr).
          MEM e (CL_ruleEqs env) ==>
          (?(ds:CL_Expr list) (u:CL_Level) (ty:CL_Expr) (lhs:CL_Expr) (rhs:CL_Expr).
             e =
               FOLDR CL_Expr_forallE
                 (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
                 ds /\
             (!(phi:CL_Name -> num) (rho:num -> 'V) (vs:'V list) (rho':num -> 'V).
                LENGTH vs = LENGTH ds ==>
                CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
                  (FOLDR CL_Expr_forallE
                     (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
                     ds)
                  vs
                  rho'
                  (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs) ==>
                (!(TT:'V) (L1:'V) (R:'V).
                   CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' ty TT ==>
                   CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' lhs L1 ==>
                   CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' rhs R ==>
                   L.Mem TT (CL_SetTheory_univ L (CL_Level_eval phi u)) /\
                   L.Mem L1 TT /\
                   L.Mem R TT /\
                   L1 = R)))))
Proof
  rpt strip_tac >>
  drule ruleEq_source >> strip_tac >>
  drule CL_Model_iotaEq_inv >> strip_tac >>
  qpat_x_assum `e = FOLDR CL_Expr_forallE _ _`
    (fn h => let
      val [_, eq, ds] = snd (strip_comb (rhs (concl h)))
      val (l, r) = dest_comb eq
      val (t, lhs) = dest_comb (rand l)
      val (q, ty) = dest_comb (rand t)
      val [u] = #1 (listSyntax.dest_list (rand (rand q)))
    in map_every exists_tac [ds, u, ty, lhs, r] >>
       conj_tac >- ACCEPT_TAC h
    end) >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  `LENGTH vs = LENGTH pre + LENGTH fd` by fs [LENGTH_APPEND] >>
  qpat_assum `CL_Model_Fits _ _ _ _ _ (FOLDR _ _ (pre ++ fd)) vs rho' _`
    (fn f => qpat_assum `CL_SetTheory L` (fn law =>
      qpat_assum `LENGTH vs = LENGTH pre + LENGTH fd` (fn len =>
        mp_tac (MATCH_MP (SPEC_ALL ruleEq_fits_cut) (CONJ law (CONJ len f)))))) >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `rho' = _` SUBST_ALL_TAC >>
  qabbrev_tac `xs = TAKE (LENGTH pre) (vs:'V list)` >>
  qabbrev_tac `fs = DROP (LENGTH pre) (vs:'V list)` >>
  `LENGTH pre = rP` by metis_tac [CL_Model_stripPis_eq_foldr] >>
  `LENGTH fd = rl.nfields` by metis_tac [CL_Model_stripPis_eq_foldr] >>
  `LENGTH xs = rP /\ LENGTH fs = rl.nfields` by simp [] >>
  rpt gen_tac >> rpt disch_tac >>
  drule_all ruleEq_lhs_inv >> strip_tac >>
  drule_all ruleEq_major_inv >> strip_tac >>
  drule_all ruleEq_rhs_inv >> strip_tac >>
  sg `CL_Model_RecRuleFit L env (FST m) phi cv mI rP rl` >- metis_tac [] >>
  qspecl_then [`L`,`FST m`,`SND m`,`env`,`phi`,`rho`,`cv`,`mI`,`rP`,`isK`,`rules`,`rl`,`cvj`,`cnP`,`cnF`,`iT`,`pre`,`rest`,`idx`,`body`,`u`,`pd`,`ctorBody`,`fd`,`concl`,`xs`,`fs`,
    `CL_RecRule_iotaParams rl rP cnP`,`DROP cnP (CL_Expr_getAppArgs concl)`,
    `CL_Expr_mkAppN (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams)) (MAP (\x. CL_Expr_liftLooseBVars rl.nfields 0 x) (CL_RecRule_iotaParams rl rP cnP) ++ MAP (\j. CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields))`,
    `MAP (\j. CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields)`,
    `TT`,`L1`,`R`,`F'`,`Is`,`Maj`,`Cv`,`Ps`,`Rv`] mp_tac ruleEq_core >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC

QED
