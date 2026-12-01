Theory CL3_Model_CtxOkP_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Shift CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Semantics_Interp_1 CL_Semantics_Sat_1
  CL_Verify_Shift_1 CL_Verify_Denote_Inst_1 CL_Model_WellDenotedTransport_1 CLT_Term_Subst CL_Semantics_Kit_1
  CL_Model_Env_EnvModel_1 CL_Verify_Leaves_1 CL_Kernel_ExprOps_1 CL3_Model_CtxOkKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtxOkP  Model_CtxOkP.lean:40 *)
Definition CL_Model_CtxOkP_def:
  (CL_Model_CtxOkP : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_Term_Term list -> CL_Expr -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (d:num)
    (Deltaa:CL_Term_Term list)
    (e:CL_Expr) <=>
    LENGTH Deltaa = d /\
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves e) ==>
       FST l < d /\
       CL_Expr_WScoped (FST l) (SND l) /\
       (?(tl:CL_Term_Term) (Aa:CL_Term_Term).
          CL_Verify_denote m env phi (FST l) (SND l) = SOME tl /\
          oEL (d - 1 - FST l) Deltaa = SOME Aa /\
          (!(sigma:num -> 'V).
             CL_Semantics_Sat L (DROP (d - FST l) Deltaa) sigma ==>
             CL_Semantics_interp L sigma tl = CL_Semantics_interp L sigma Aa /\
             CL_Model_WellDenotedTy L sigma tl)))
End
(* Lean: ConLeche.Model.CtxOkP.toCtxOk  Model_CtxOkP.lean:51 *)
Theorem CL_Model_CtxOkP_toCtxOk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr).
          CL_Model_CtxOkP L env m phi d Deltaa e ==> CL_Model_CtxOk L env m phi d Deltaa e))
Proof
  PURE_REWRITE_TAC [CL_Model_CtxOkP_def, CL_Model_CtxOk_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!l. MEM l _ ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac [CL_Expr_WScoped_fvarsBelow] >>
  qexistsl_tac [`CL_Term_Term_liftN (d - FST l) tl 0`, `Aa`] >>
  conj_tac >-
   (`!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
      metis_tac [CL_Model_EnvModel_acval_closed] >>
    `FST l <= d` by decide_tac >>
    qpat_x_assum `!n psi k. CL_Term_Term_liftN _ _ _ = _` (fn h =>
      mp_tac (Q.SPECL [`FST (l:num # CL_Expr)`, `SND (l:num # CL_Expr)`]
        (MATCH_MP (Q.SPECL [`env`, `phi`, `m`] CL_Verify_denote_lift) h))) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `d` mp_tac) >> simp []) >>
  `!j:num. j + (d - 1 - FST l) + 1 = j + (d - FST l)` by decide_tac >>
  simp [CL_Semantics_interp_liftN, CL_Model_WellDenotedTy_liftN, CL_Semantics_shiftE_def] >>
  conj_tac >> rpt strip_tac >>
  `CL_Semantics_Sat L (DROP (d - FST l) Deltaa) (\j. rho (j + (d - FST l)))` by
    (qspecl_then [`L`, `Deltaa`, `rho`] mp_tac CL_Semantics_Sat_drop >>
     simp [] >> disch_then (qspec_then `d - FST l` mp_tac) >> simp []) >>
  qpat_x_assum `!sigma. CL_Semantics_Sat _ _ sigma ==> _`
    (qspec_then `\j. rho (j + (d - FST l))` mp_tac) >> simp []
QED
(* Lean: ConLeche.Model.CtxOkP.of_subset  Model_CtxOkP.lean:72 *)
Theorem CL_Model_CtxOkP_of_subset:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr) (e':CL_Expr).
          CL_Model_CtxOkP L env m phi d Deltaa e ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)) ==>
          CL_Model_CtxOkP L env m phi d Deltaa e'))
Proof
  rw [CL_Model_CtxOkP_def] >> metis_tac []
QED
(* Lean: ConLeche.Model.CtxOkP.forallE_ty  Model_CtxOkP.lean:77 *)
Theorem CL_Model_CtxOkP_forallE_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr).
          CL_Model_CtxOkP L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
          CL_Model_CtxOkP L env m phi d Deltaa ty))
Proof
  rw [CL_Model_CtxOkP_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED
(* Lean: ConLeche.Model.CtxOkP.forallE_body  Model_CtxOkP.lean:81 *)
Theorem CL_Model_CtxOkP_forallE_body:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr).
          CL_Model_CtxOkP L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
          CL_Model_CtxOkP L env m phi d Deltaa body))
Proof
  rw [CL_Model_CtxOkP_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

Theorem ctxOkP_wScoped_from_leaves:
  !e d. (!l. MEM l (CL_Expr_fvarLeaves e) ==>
              FST l < d /\ CL_Expr_WScoped (FST l) (SND l)) ==>
        CL_Expr_WScoped d e
Proof
  Induct >>
  simp [CL_Expr_fvarLeaves_def, CL_Expr_WScoped_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac []
QED
(* Lean: ConLeche.Model.CtxOkP.openS  Model_CtxOkP.lean:85 *)
Theorem CL_Model_CtxOkP_openS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr) (ta:CL_Term_Term).
          CL_Model_CtxOkP L env m phi d Deltaa ty ==>
          CL_Model_CtxOkP L env m phi d Deltaa body ==>
          CL_Verify_denote m env phi d ty = SOME ta ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta) ==>
          CL_Model_CtxOkP L env m phi (d + 1) (ta :: Deltaa)
            (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_Expr_WScoped d ty` by metis_tac [ctxOkP_wScoped_from_leaves, CL_Model_CtxOkP_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [CL_Model_CtxOkP_def]) >>
  REWRITE_TAC [CL_Model_CtxOkP_def] >>
  qpat_x_assum `LENGTH _ = _ /\ _` strip_assume_tac >>
  qpat_x_assum `LENGTH _ = _ /\ _` strip_assume_tac >>
  conj_tac >- simp [ADD1] >> gen_tac >> disch_tac >>
  drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >> disch_tac >>
  Cases_on `l = (d,ty)`
  >- (gvs [oEL_def, DROP_def] >> metis_tac []) >>
  `FST l < d /\ CL_Expr_WScoped (FST l) (SND l) /\
    ?tl Aa. CL_Verify_denote m env phi (FST l) (SND l) = SOME tl /\
      oEL (d - 1 - FST l) Deltaa = SOME Aa /\
      !sigma. CL_Semantics_Sat L (DROP (d - FST l) Deltaa) sigma ==>
        CL_Semantics_interp L sigma tl = CL_Semantics_interp L sigma Aa /\
        CL_Model_WellDenotedTy L sigma tl` by metis_tac [] >>
  `FST l < d + 1` by decide_tac >>
  `d + 1 - FST l = SUC (d - FST l)` by decide_tac >>
  `d + 1 - 1 - FST l = SUC (d - 1 - FST l)` by decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`tl`, `Aa`] >> fs [oEL_def, DROP_def]
QED
(* Lean: ConLeche.Model.CtxOkP.drop  Model_CtxOkP.lean:115 *)
Theorem CL_Model_CtxOkP_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (h:num) (Deltaa:CL_Term_Term list) (e:CL_Expr) (e':CL_Expr).
          CL_Model_CtxOkP L env m phi d Deltaa e ==>
          h <= d ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e) /\ FST l < h) ==>
          CL_Model_CtxOkP L env m phi h (DROP (d - h) Deltaa) e'))
Proof
  PURE_REWRITE_TAC [CL_Model_CtxOkP_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> conj_tac
  >- (simp [LENGTH_DROP] >> decide_tac) >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves e') ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves e) ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`tl`, `Aa`] >> PURE_REWRITE_TAC [oEL_DROP, DROP_DROP_T] >>
  `d - h + (h - 1 - FST l) = d - 1 - FST l` by decide_tac >>
  `h - FST l + (d - h) = d - FST l` by decide_tac >> fs []
QED

Theorem ctx_oEL_append_right:
  !xs ys n. LENGTH xs <= n ==> oEL n (xs ++ ys) = oEL (n - LENGTH xs) ys
Proof
  Induct >> simp [] >> rpt gen_tac >> Cases_on `n` >> simp [oEL_def]
QED

Theorem ctx_oEL_append_left:
  !xs ys n. n < LENGTH xs ==> oEL n (xs ++ ys) = oEL n xs
Proof
  Induct >> simp [] >> rpt gen_tac >> Cases_on `n` >> simp [oEL_def]
QED
(* Lean: ConLeche.Model.CtxOkP.extend  Model_CtxOkP.lean:126 *)
Theorem CL_Model_CtxOkP_extend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (h:num) (g:num) (Delta:CL_Term_Term list) (Ts:CL_Term_Term list) (e:CL_Expr).
          LENGTH Ts = g ==>
          LENGTH Delta = h ==>
          (!(l:num # CL_Expr).
             MEM l (CL_Expr_fvarLeaves e) ==>
             FST l < h /\
             CL_Expr_WScoped (FST l) (SND l) /\
             (?(tl:CL_Term_Term) (Aa:CL_Term_Term).
                CL_Verify_denote m env phi (FST l) (SND l) = SOME tl /\
                oEL (h - 1 - FST l) Delta = SOME Aa /\
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L (DROP (h - FST l) Delta) sigma ==>
                   CL_Semantics_interp L sigma tl = CL_Semantics_interp L sigma Aa /\
                   CL_Model_WellDenotedTy L sigma tl)) \/
             (?(p:num).
                p < g /\
                FST l = h + p /\
                CL_Expr_WScoped (FST l) (SND l) /\
                (?(tl:CL_Term_Term).
                   CL_Verify_denote m env phi (FST l) (SND l) = SOME tl /\
                   oEL (g - 1 - p) Ts = SOME tl /\
                   (!(sigma:num -> 'V).
                      CL_Semantics_Sat L (DROP (g - p) (Ts ++ Delta)) sigma ==>
                      CL_Model_WellDenotedTy L sigma tl)))) ==>
          CL_Model_CtxOkP L env m phi (h + g) (Ts ++ Delta) e))
Proof
  PURE_REWRITE_TAC [CL_Model_CtxOkP_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  conj_tac >- simp [] >> gen_tac >> disch_tac >>
  qpat_x_assum `!l. MEM l _ ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac
  >- (conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`tl`, `Aa`] >>
      `h + g - 1 - FST l - LENGTH Ts = h - 1 - FST l` by decide_tac >>
      `LENGTH Ts <= h + g - 1 - FST l` by decide_tac >>
      `h + g - FST l - LENGTH Ts = h - FST l` by decide_tac >>
      `LENGTH Ts <= h + g - FST l` by decide_tac >>
      `oEL (h + g - 1 - FST l) (Ts ++ Delta) =
       oEL (h + g - 1 - FST l - LENGTH Ts) Delta` by
        (irule ctx_oEL_append_right >> first_assum ACCEPT_TAC) >>
      `DROP (h + g - FST l) (Ts ++ Delta) =
       DROP (h + g - FST l - LENGTH Ts) Delta` by
        (irule DROP_APPEND2 >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `h + g - 1 - FST l - LENGTH Ts = h - 1 - FST l` (fn th =>
        qpat_x_assum `oEL _ (_ ++ _) = oEL _ _` (assume_tac o REWRITE_RULE [th])) >>
      qpat_x_assum `h + g - FST l - LENGTH Ts = h - FST l` (fn th =>
        qpat_x_assum `DROP _ (_ ++ _) = DROP _ _` (assume_tac o REWRITE_RULE [th])) >>
      PURE_ASM_REWRITE_TAC [] >> simp []) >>
  conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`tl`, `tl`] >>
  `h + g - 1 - FST l = g - 1 - p` by decide_tac >>
  `g - 1 - p < LENGTH Ts` by decide_tac >>
  `h + g - FST l = g - p` by decide_tac >>
  `oEL (g - 1 - p) (Ts ++ Delta) = oEL (g - 1 - p) Ts` by
    (irule ctx_oEL_append_left >> first_assum ACCEPT_TAC) >>
  PURE_ASM_REWRITE_TAC [] >> simp []
QED

(* Qualify fvarTypeD to select the trusted T3 constant, not its T2 namesake. *)
(* Lean: ConLeche.Model.ctxOkP_of_openers  Model_CtxOkP.lean:163 *)
Theorem CL_Model_ctxOkP_of_openers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (k:num) (fvs:CL_Expr list) (Aa:num -> CL_Term_Term) (Deltaa:CL_Term_Term list).
          LENGTH Deltaa = k ==>
          (!(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
          (!(x:CL_Expr). MEM x fvs ==> CL_Expr_WScoped k x) ==>
          (!(i:num) (x:CL_Expr).
             oEL i fvs = SOME x ==> CL_Verify_denote m env phi i (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x) = SOME (Aa i)) ==>
          (!(e:CL_Expr) (n:num).
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l < n) ==>
             (!(i:num). i < n ==> oEL (k - 1 - i) Deltaa = SOME (Aa i)) ==>
             (!(i:num).
                i < n ==>
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L (DROP (k - i) Deltaa) sigma ==> CL_Model_WellDenotedTy L sigma (Aa i))) ==>
             CL_Model_CtxOkP L env m phi k Deltaa e)))
Proof
  PURE_REWRITE_TAC [CL_Model_CtxOkP_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >> gen_tac >> disch_tac >>
  `MEM (CL_Expr_fvar (FST l) (SND l)) fvs` by metis_tac [] >>
  `?i. oEL i fvs = SOME (CL_Expr_fvar (FST l) (SND l))` by
    metis_tac [MEM_EL, oEL_EQ_EL] >>
  `?ty. CL_Expr_fvar (FST l) (SND l) = CL_Expr_fvar i ty` by metis_tac [] >>
  `CL_Expr_WScoped k (CL_Expr_fvar (FST l) (SND l))` by metis_tac [] >>
  `FST l < n` by metis_tac [] >>
  `FST l < k /\ CL_Expr_WScoped (FST l) (SND l)` by fs [CL_Expr_WScoped_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  `FST l = i` by fs [] >>
  `CL_Verify_denote m env phi (FST l) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD (CL_Expr_fvar (FST l) (SND l))) = SOME (Aa (FST l))` by metis_tac [] >>
  qexistsl_tac [`Aa (FST l)`, `Aa (FST l)`] >>
  fs [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def] >> metis_tac []
QED
