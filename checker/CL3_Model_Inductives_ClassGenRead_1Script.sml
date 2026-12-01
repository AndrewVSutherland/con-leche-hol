Theory CL3_Model_Inductives_ClassGenRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Name CL_Verify_Subst_1 CLT_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_IndFrame_1
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL_Verify_Denote_1 CLT_Term_Syntax CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Kernel_Env CLT_Verify_Denote CL_Semantics_Tower_TowerKit_1
  CL_Verify_Denote_ErasedEq_1 CL_Kernel_ExprOps_1 CL_Model_OpenedCtx_1 CLT_Model_Env_EnvModel
  CLT_Verify_Denote_VClosed CL_Verify_Denote_Shift_2 CLT_Verify_Shift CL3_Verify_Inductives_ClassGenSyntax_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_Inductives_GenRec_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_NestPosOut_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.erasedEq_mkAppN_inv  Model_Inductives_ClassGenRead.lean:47 *)
Theorem CL_Model_erasedEq_mkAppN_inv:
  !(ass:CL_Expr list) (e:CL_Expr) (f:CL_Expr).
    CL_Expr_ErasedEq e (CL_Expr_mkAppN f ass) ==>
    (?(f':CL_Expr) (as':CL_Expr list).
       e = CL_Expr_mkAppN f' as' /\ CL_Expr_ErasedEq f' f /\ LENGTH as' = LENGTH ass)
Proof
  Induct >- simp [CL_Expr_mkAppN_def, LENGTH_NIL] >>
  simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  Cases_on `f'` >> gvs [CL_Expr_ErasedEq_def] >>
  rename1 `CL_Expr_ErasedEq ff f` >> rename1 `CL_Expr_ErasedEq aa h` >>
  qexistsl_tac [`ff`, `aa::as'`] >> simp [CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Model.EndsInSort.closeTelescope  Model_Inductives_ClassGenRead.lean:57 *)
Theorem CL_Model_EndsInSort_closeTelescope:
  !(u:CL_Level) (m:num) (B:CL_Expr).
    CL_EndsInSort m u B ==>
    (!(nds:CL_Expr list) (i:num). CL_EndsInSort (LENGTH nds + m) u (CL_closeTelescope nds i B))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_closeTelescope_def, ADD_CLAUSES, CL_EndsInSort_def] >>
  rpt gen_tac >> irule CL_EndsInSort_abstract1 >> fs [ADD_COMM]
QED

Theorem classRead_filter_congr[local]:
  !xs p q. (!x. MEM x xs ==> p x = q x) ==> FILTER p xs = FILTER q xs
Proof
  Induct >> simp [] >> metis_tac [FILTER]
QED

Theorem classRead_oEL_append[local]:
  !xs ys k. oEL k (xs ++ ys) =
    if k < LENGTH xs then oEL k xs else oEL (k - LENGTH xs) ys
Proof
  rw [oEL_THM, EL_APPEND_EQN] >> gvs [] >> decide_tac
QED

(* Lean: ConLeche.Model.filter_range_getElem_count  Model_Inductives_ClassGenRead.lean:69 *)
Theorem CL_Model_filter_range_getElem_count:
  !(p:num -> bool) (n:num) (c:num) (s:num).
    oEL c (FILTER p (COUNT_LIST n)) = SOME s ==> LENGTH (FILTER p (COUNT_LIST s)) = c /\ s < n /\ p s
Proof
  gen_tac >> Induct_on `n` >- simp [COUNT_LIST_SNOC, oEL_def] >>
  rpt gen_tac >>
  simp [Once COUNT_LIST_SNOC, SNOC_APPEND, FILTER_APPEND_DISTRIB] >>
  Cases_on `p n` >> simp [] >>
  TRY (strip_tac >> first_x_assum drule >> simp []) >>
  simp [classRead_oEL_append] >>
  Cases_on `c < LENGTH (FILTER p (COUNT_LIST n))` >> simp []
  >- (strip_tac >> first_x_assum drule >> simp []) >>
  rw [oEL_def] >> gvs [oEL_def]
QED

(* Lean: ConLeche.Model.motiveSlot_count  Model_Inductives_ClassGenRead.lean:98 *)
Theorem CL_Model_motiveSlot_count:
  !(slots:CL_ClassSlot list) (c:num) (s:num).
    CL_ClassRead_motiveSlot (<| slots := slots ; recCls := [] |> : CL_ClassRead) c = SOME s ==>
    CL_ClassGen_motiveCount slots s = c /\
    (?(key:CL_ClassKey). oEL s slots = SOME (CL_ClassSlot_motive key))
Proof
  rpt gen_tac >> simp [CL_ClassRead_motiveSlot_def] >>
  disch_then (strip_assume_tac o MATCH_MP CL_Model_filter_range_getElem_count) >>
  conj_tac
  >- (simp [CL_ClassGen_motiveCount_def] >>
      first_x_assum (SUBST1_TAC o SYM) >> AP_TERM_TAC >>
      irule classRead_filter_congr >> simp [MEM_COUNT_LIST, CL_List_getD_def] >>
      rpt strip_tac >> `x < LENGTH slots` by decide_tac >>
      simp [oEL_THM, CL_Option_getD_def] >> Cases_on `EL x slots` >> simp []) >>
  Cases_on `oEL s slots` >> gvs [] >> Cases_on `x` >> gvs []
QED

(* Lean: ConLeche.Model.ClassGen.motiveTy_endsInSort  Model_Inductives_ClassGenRead.lean:122 *)
Theorem CL_Model_ClassGen_motiveTy_endsInSort:
  !(g:CL_ClassGen) (c:num) (d:num) (TT:CL_Expr).
    CL_ClassGen_motiveTy g c d = SOME TT ==>
    CL_EndsInSort ((CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1) g.elim TT
Proof
  rpt gen_tac >> simp [CL_ClassGen_motiveTy_def] >>
  Cases_on `CL_ClassGen_major g c d` >> simp [] >> PairCases_on `x` >>
  simp [] >> strip_tac >> gvs [] >>
  drule_then strip_assume_tac CL_ClassGen_major_inv >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  mp_tac (Q.SPECL [`g.elim`,`SUC 0`,`CL_Expr_forallE x1 (CL_Expr_sort g.elim)`]
    CL_Model_EndsInSort_closeTelescope) >>
  simp [GSYM ADD1, GSYM ONE, CL_EndsInSort_def] >>
  disch_then (qspecl_then [`MAP CL_classBinder x0`,`d`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.fvarLeaves_mkAppN_head  Model_Inductives_ClassGenRead.lean:136 *)
Theorem CL_Model_fvarLeaves_mkAppN_head:
  !(i:num) (TT:CL_Expr) (ass:CL_Expr list) (f:CL_Expr).
    MEM (i, TT) (CL_Expr_fvarLeaves f) ==> MEM (i, TT) (CL_Expr_fvarLeaves (CL_Expr_mkAppN f ass))
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_Expr_mkAppN_def] >>
  metis_tac [CL_Expr_fvarLeaves_def, MEM_APPEND]
QED

(* Lean: ConLeche.Model.fvIdx  Model_Inductives_ClassGenRead.lean:146 *)
Definition CL_Model_fvIdx_def:
  (CL_Model_fvIdx : CL_Expr -> num) (CL_Expr_fvar i _) = i /\
  (CL_Model_fvIdx : CL_Expr -> num) _ = 0
End

(* Lean: ConLeche.Model.consList_prefix_getD'  Model_Inductives_ClassGenRead.lean:155 *)
Theorem CL_Model_consList_prefix_getD':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(xs:'V list) (bs:'V list) (rho:num -> 'V) (k:num).
       k < LENGTH xs ==>
       CL_Semantics_consList (xs ++ bs) rho (LENGTH bs + LENGTH xs - 1 - k) =
         CL_List_getD xs k (CL_SetTheory_pt L))
Proof
  rpt strip_tac >>
  `LENGTH bs + LENGTH xs - 1 - k < LENGTH (xs ++ bs)` by simp [] >>
  drule CL_Semantics_consList_getD_of_lt >>
  disch_then (qspecl_then [`xs ++ bs`, `rho`, `LENGTH bs + LENGTH xs - 1 - k`] mp_tac) >>
  impl_tac >- simp [] >> disch_then SUBST1_TAC >>
  `LENGTH (xs ++ bs) - 1 - (LENGTH bs + LENGTH xs - 1 - k) = k`
     by (simp [] >> decide_tac) >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Model.interp_denote_fvarSpine  Model_Inductives_ClassGenRead.lean:163 *)
Theorem CL_Model_interp_denote_fvarSpine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (vs:'V list) (d:num).
       LENGTH vs = d ==>
       (!(ass:CL_Expr list) (f:CL_Expr) (fa:CL_Term_Term).
          CL_Verify_denote acval env phi d f = SOME fa ==>
          (!(a:CL_Expr). MEM a ass ==> (?(i:num) (TT:CL_Expr). a = CL_Expr_fvar i TT /\ i < d)) ==>
          (?(ra:CL_Term_Term).
             CL_Verify_denote acval env phi d (CL_Expr_mkAppN f ass) = SOME ra /\
             CL_Semantics_interp L (CL_Semantics_consList vs rho) ra =
               FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L (CL_Semantics_consList vs rho) fa)
                 (MAP (\(a:CL_Expr). CL_List_getD vs (CL_Model_fvIdx a) (CL_SetTheory_pt L)) ass))))
Proof
  gen_tac >> strip_tac >> ntac 6 gen_tac >> strip_tac >>
  Induct >- (simp [CL_Expr_mkAppN_def] >> metis_tac []) >>
  PURE_REWRITE_TAC [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  `?i TT. h = CL_Expr_fvar i TT /\ i < d` by
    (qpat_x_assum `!a. MEM a (h::ass) ==> _` (qspec_then `h` mp_tac) >> simp []) >>
  gvs [] >>
  first_x_assum (qspecl_then [`CL_Expr_app f (CL_Expr_fvar i TT)`,
                             `CL_Term_Term_app fa (CL_Term_Term_bvar (LENGTH vs - 1 - i))`] mp_tac) >>
  impl_tac
  >- (simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >> metis_tac []) >>
  strip_tac >> qexists_tac `ra` >>
  simp [CL_Semantics_interp_def, CL_Model_fvIdx_def] >>
  `LENGTH vs - 1 - i < LENGTH vs` by decide_tac >>
  `LENGTH vs - 1 - (LENGTH vs - 1 - i) = i` by decide_tac >>
  drule CL_Semantics_consList_getD_of_lt >>
  disch_then (qspecl_then [`vs`, `rho`, `LENGTH vs - 1 - i`] mp_tac) >> simp []
QED

Theorem classRead_getD_append_right[local]:
  !xs ys k d. k < LENGTH ys ==>
    CL_List_getD (xs ++ ys) (LENGTH xs + k) d = CL_List_getD ys k d
Proof
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

Theorem classRead_spine_values[local]:
  !ifs maj pre (xs:'V list) zs x d.
    LENGTH xs = pre /\ LENGTH ifs = LENGTH zs /\
    (!k. k < LENGTH ifs ==> ?ty. EL k ifs = CL_Expr_fvar (pre + k) ty) ==>
    MAP (\a. CL_List_getD (xs ++ (zs ++ [x])) (CL_Model_fvIdx a) d)
        (ifs ++ [CL_Expr_fvar (pre + LENGTH ifs) maj]) = zs ++ [x]
Proof
  rpt strip_tac >> gvs [] >>
  `CL_List_getD (xs ++ (zs ++ [x])) (LENGTH xs + LENGTH zs) d = x` by
    (simp [CL_List_getD_def, classRead_oEL_append, oEL_def, CL_Option_getD_def]) >>
  simp [MAP_APPEND, CL_Model_fvIdx_def] >>
  simp [LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >> res_tac >>
  simp [CL_Model_fvIdx_def, classRead_getD_append_right] >>
  simp [CL_List_getD_def, classRead_oEL_append, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.classGenRecTy_concl  Model_Inductives_ClassGenRead.lean:189 *)
Theorem CL_Model_classGenRecTy_concl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (g:CL_ClassGen).
       CL_ClassGenScoped g ==>
       (!(c:num) (s:num).
          CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) c = SOME s ==>
          (!(gty:CL_Expr) (ea:CL_Term_Term).
             CL_classGenRecTy g c = SOME gty ==>
             CL_Verify_denote acval env phi 0 gty = SOME ea ==>
             (!(pps:CL_Term_Term list) (b:CL_Term_Term).
                CL_Semantics_stripPisAV
                  (LENGTH g.pre + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1)
                  ea =
                  SOME (pps, b) ==>
                (!(rho:num -> 'V) (xs:'V list) (zs:'V list) (x:'V).
                   LENGTH xs = LENGTH g.pre ==>
                   LENGTH zs = (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx ==>
                   CL_Semantics_interp L (CL_Semantics_consList (xs ++ (zs ++ [x])) rho) b =
                     FOLDL (CL_SetTheory_app L) (CL_List_getD xs (g.nP + s) (CL_SetTheory_pt L)) (zs ++ [x]))))))
Proof
  rpt strip_tac >>
  `CL_ClassGen_prefixBinders g = SOME g.pre` by fs [CL_ClassGenScoped_def] >>
  `LENGTH g.pre = g.nP + LENGTH g.slots`
    by metis_tac [CL_ClassGen_prefixBinders_scoped] >>
  `s < LENGTH g.slots` by (drule CL_ClassRead_motiveSlot_lt >> simp []) >>
  drule_then assume_tac CL_ClassGen_motVar_eq >>
  drule_all_then strip_assume_tac CL_classGenRecTy_spec >>
  `g.nP <= LENGTH g.pre` by decide_tac >>
  drule_all_then strip_assume_tac CL_ClassGen_major_scoped >>
  qabbrev_tac `nds = g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]` >>
  qabbrev_tac `sp = ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj]` >>
  qabbrev_tac `hd = CL_Expr_fvar (g.nP + s) (CL_Expr_sort CL_Level_zero)` >>
  qabbrev_tac `body = CL_Expr_mkAppN hd sp` >>
  `CL_ClassGen_motVar g c = hd` by simp [Abbr `hd`] >>
  `gty = CL_closeTelescope nds 0 body` by simp [Abbr `body`] >>
  `CL_Expr_looseBVarsBounded 0 body` by
    (qpat_x_assum `CL_Expr_looseBVarsBounded 0 _` mp_tac >> simp [Abbr `body`]) >>
  `LENGTH nds = LENGTH g.pre + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1`
    by simp [Abbr `nds`] >>
  `?fvs oexpr. CL_openPisAtFvars (LENGTH nds) gty 0 = SOME (fvs,oexpr) /\
     CL_Expr_ErasedEq oexpr body`
    by (mp_tac (Q.SPECL [`nds`,`0`,`body`,`gty`] CL_Model_open_of_erasedEq_closeTelescope) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- simp [CL_Expr_ErasedEq_rfl] >>
        strip_tac >> qexistsl_tac [`xs'`,`rest`] >> simp []) >>
  drule_all_then strip_assume_tac CL_Model_denote_openPis >>
  rename1 `CL_Expr_ErasedEq oexpr body` >>
  rename1 `CL_Verify_denote acval env phi (0 + LENGTH nds) oexpr = SOME b'` >>
  `b' = b` by
    (qpat_x_assum `CL_Semantics_stripPisAV (LENGTH nds) _ = _` mp_tac >>
     qpat_x_assum `LENGTH nds = _` SUBST1_TAC >> simp []) >>
  `CL_Verify_denote acval env phi (LENGTH nds) body = SOME b` by
    (qpat_x_assum `CL_Expr_ErasedEq oexpr body`
      (fn he => SUBST1_TAC (SYM (Q.SPEC `LENGTH (nds:CL_Expr list)`
        (MATCH_MP (Q.SPECL [`acval`,`env`,`phi`,`oexpr`,`body`] CL_Verify_denote_erasedEq) he)))) >>
     qpat_x_assum `CL_Verify_denote _ _ _ _ oexpr = SOME b'` mp_tac >> simp []) >>
  qabbrev_tac `vs = xs ++ (zs ++ [x])` >>
  `LENGTH vs = LENGTH nds` by simp [Abbr `vs`] >>
  `!k. k < LENGTH ifs ==> ?ty. EL k ifs = CL_Expr_fvar (LENGTH g.pre + k) ty` by
    (rpt strip_tac >> qpat_x_assum `!k x. oEL k ifs = SOME x ==> _`
      (qspecl_then [`k`,`EL k ifs`] mp_tac) >>
     simp [oEL_THM] >> strip_tac >> qexists_tac `ty` >> simp []) >>
  `!a. MEM a sp ==> ?i ty. a = CL_Expr_fvar i ty /\ i < LENGTH nds` by
    (simp [Abbr `sp`] >> rpt strip_tac
     >- (qpat_x_assum `MEM a ifs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         first_x_assum drule >> strip_tac >>
         qexistsl_tac [`LENGTH g.pre + n`,`ty`] >> simp [] >> decide_tac) >>
     qexistsl_tac [`LENGTH g.pre + LENGTH ifs`,`maj`] >> simp []) >>
  qpat_x_assum `LENGTH vs = LENGTH nds` (fn hl =>
    qpat_x_assum `CL_SetTheory L` (fn hL =>
      mp_tac (Q.SPECL [`sp`,`hd`,`CL_Term_Term_bvar (LENGTH (nds:CL_Expr list) - 1 - (g.nP + s))`]
        (MATCH_MP (Q.SPECL [`acval`,`env`,`phi`,`rho`,`vs`,`LENGTH (nds:CL_Expr list)`]
          (MATCH_MP (Q.SPEC `L` CL_Model_interp_denote_fvarSpine) hL)) hl)) >>
      assume_tac hL)) >>
  impl_tac >- simp [Abbr `hd`, CL_Verify_denote_fvar] >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `ra = b` by
    (qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_mkAppN hd sp) = SOME ra` mp_tac >>
     qpat_x_assum `CL_Verify_denote _ _ _ _ body = SOME b` mp_tac >> simp [Abbr `body`]) >>
  `g.nP + s < LENGTH xs` by decide_tac >>
  `LENGTH nds - 1 - (g.nP + s) = LENGTH (zs ++ [x]) + LENGTH xs - 1 - (g.nP + s)`
    by (simp [] >> decide_tac) >>
  `CL_Semantics_interp L (CL_Semantics_consList vs rho)
     (CL_Term_Term_bvar (LENGTH nds - 1 - (g.nP + s))) = CL_List_getD xs (g.nP + s) (CL_SetTheory_pt L)`
    by (qpat_x_assum `LENGTH nds - 1 - (g.nP + s) = _` SUBST1_TAC >>
        PURE_REWRITE_TAC [CL_Semantics_interp_def] >>
        qpat_x_assum `Abbrev (vs = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        irule CL_Model_consList_prefix_getD' >> simp []) >>
  `MAP (\a. CL_List_getD vs (CL_Model_fvIdx a) (CL_SetTheory_pt L)) sp = zs ++ [x]`
    by (qpat_x_assum `Abbrev (vs = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        qpat_x_assum `Abbrev (sp = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        irule classRead_spine_values >> simp []) >>
  qpat_x_assum `CL_Semantics_interp L (CL_Semantics_consList vs rho) ra = FOLDL _ _ _` mp_tac >>
  qpat_x_assum `MAP _ sp = _` SUBST1_TAC >>
  qpat_x_assum `CL_Semantics_interp L (CL_Semantics_consList vs rho) (CL_Term_Term_bvar _) = _` SUBST1_TAC >>
  simp [Abbr `vs`]
QED

(* Lean: ConLeche.Model.IsReadingAt  Model_Inductives_ClassGenRead.lean:276 *)
Definition CL_Model_IsReadingAt_def:
  (CL_Model_IsReadingAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (D:num)
    (a:CL_Term_Term) <=>
    ?(e:CL_Expr). CL_ScB D e /\ CL_Verify_denote m env phi D e = SOME a
End

(* Lean: ConLeche.Model.IsReadingAt.below  Model_Inductives_ClassGenRead.lean:281 *)
Theorem CL_Model_IsReadingAt_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (D:num) (a:CL_Term_Term).
          CL_Model_IsReadingAt L env m phi D a ==> CL_Term_Term_bvarsBelow D a))
Proof
  rw [CL_Model_IsReadingAt_def, CL_ScB_def, CL_Model_EnvModel_def] >>
  metis_tac [CL_Verify_denote_bvarsBelow]
QED
