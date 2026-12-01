Theory CL3_Model_CtxOkKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Kernel_ExprOps CLT_Model_Currency CLT_Verify_Denote
  CL_Verify_Denote_OpenRevDenote_1 CL_Model_CtxOkKit_1 CL_Semantics_Kit_1 CL_Verify_Shift_1 CL_Semantics_Sat_1
  CL_Verify_Leaves_1 CLT_Term_Subst CL_Model_Env_EnvModel_1 CL_Term_Subst_1 CL_Verify_Denote_Depth_3
  CL3_Model_WellDenotedTransport_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtxOk.of_fvarLeaves_nil  Model_CtxOkKit.lean:35 *)
Theorem CL_Model_CtxOk_of_fvarLeaves_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr).
          LENGTH Deltaa = d ==> CL_Expr_fvarLeaves e = [] ==> CL_Model_CtxOk L env m phi d Deltaa e))
Proof
  simp [CL_Model_CtxOk_def]
QED

(* Lean: ConLeche.Model.CtxOk.nil  Model_CtxOkKit.lean:43 *)
Theorem CL_Model_CtxOk_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (e:CL_Expr). CL_Expr_fvarLeaves e = [] ==> CL_Model_CtxOk L env m phi 0 [] e))
Proof
  simp [CL_Model_CtxOk_def]
QED

(* Lean: ConLeche.Model.CtxOk.of_subset  Model_CtxOkKit.lean:48 *)
Theorem CL_Model_CtxOk_of_subset:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr) (e':CL_Expr).
          CL_Model_CtxOk L env m phi d Deltaa e ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)) ==>
          CL_Model_CtxOk L env m phi d Deltaa e'))
Proof
  rw [CL_Model_CtxOk_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOk.forallE_ty  Model_CtxOkKit.lean:58 *)
Theorem CL_Model_CtxOk_forallE_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr).
          CL_Model_CtxOk L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
          CL_Model_CtxOk L env m phi d Deltaa ty))
Proof
  rw [CL_Model_CtxOk_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOk.forallE_body  Model_CtxOkKit.lean:65 *)
Theorem CL_Model_CtxOk_forallE_body:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr).
          CL_Model_CtxOk L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
          CL_Model_CtxOk L env m phi d Deltaa body))
Proof
  rw [CL_Model_CtxOk_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOk.wScoped  Model_CtxOkKit.lean:143 *)
Theorem CL_Model_CtxOk_wScoped:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr).
          CL_Model_CtxOk L env m phi d Deltaa e ==> CL_Expr_WScoped d e))
Proof
  rw [CL_Model_CtxOk_def] >> irule CL_Model_wScoped_of_leaves >>
  metis_tac [CL_Verify_Expr_fvarsBelow_of_fvarLeaves]
QED

(* Lean: ConLeche.Model.CtxOk.weakenTop  Model_CtxOkKit.lean:150 *)
Theorem CL_Model_CtxOk_weakenTop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (Ba:CL_Term_Term) (e:CL_Expr).
          CL_Model_CtxOk L env m phi d Deltaa e ==> CL_Model_CtxOk L env m phi (d + 1) (Ba :: Deltaa) e))
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d e` by metis_tac [CL_Model_CtxOk_wScoped] >>
  qpat_x_assum `CL_Model_CtxOk _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CtxOk_def]) >>
  PURE_REWRITE_TAC [CL_Model_CtxOk_def] >> conj_tac
  >- simp [ADD1] >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!l. MEM l _ ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  `CL_Expr_WScoped (FST l) (SND l)` by metis_tac [CL_Expr_WScoped_leaves] >>
  `FST l <= d` by decide_tac >>
  `CL_Expr_WScoped d (SND l)` by metis_tac [CL_Expr_WScoped_mono] >>
  `d + 1 - 1 - FST l = SUC (d - 1 - FST l)` by decide_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `CL_Verify_denote m env phi (d + 1) (SND l) = SOME (CL_Term_Term_lift tya)` by
    (imp_res_tac CL_Verify_denote_weaken_top >> fs [CL_Term_Term_lift_def]) >>
  conj_tac >- decide_tac >> conj_tac >- (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`CL_Term_Term_lift tya`, `Aa`] >>
  qpat_x_assum `d + 1 - 1 - FST l = _` SUBST1_TAC >>
  `oEL (d - (FST l + 1)) Deltaa = SOME Aa` by
    (`d - (FST l + 1) = d - 1 - FST l` by decide_tac >> metis_tac []) >>
  simp [oEL_def] >> conj_tac
  >- (rpt strip_tac >>
      `CL_Semantics_Sat L Deltaa (\j. rho (j + 1))` by
        (qspecl_then [`L:'V CL_SetTheory_ops`, `Deltaa`, `Ba`, `rho:num -> 'V`] mp_tac CL_Semantics_Sat_tail >> simp []) >>
      simp [CL_Semantics_interp_lift] >>
      AP_THM_TAC >> AP_TERM_TAC >> rw [FUN_EQ_THM] >> AP_TERM_TAC >> decide_tac) >>
  qspecl_then [`Deltaa`, `Ba`, `tya`] mp_tac
    (MATCH_MP CL_Model_WellDenotedTy_hoist_lift
      (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp []
QED

(* Lean: ConLeche.Model.CtxOk.openCongC  Model_CtxOkKit.lean:179 *)
Theorem CL_Model_CtxOk_openCongC:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (body:CL_Expr) (ty:CL_Expr) (ta1:CL_Term_Term) (ta2:CL_Term_Term).
          CL_Model_CtxOk L env m phi d Deltaa body ==>
          CL_Model_CtxOk L env m phi d Deltaa ty ==>
          CL_Verify_denote m env phi d ty = SOME ta2 ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta2) ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_interp L rho ta1 = CL_Semantics_interp L rho ta2) ==>
          CL_Model_CtxOk L env m phi (d + 1) (ta1 :: Deltaa)
            (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)))
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d ty` by metis_tac [CL_Model_CtxOk_wScoped] >>
  `CL_Model_CtxOk L env m phi (d + 1) (ta1 :: Deltaa) body` by
    metis_tac [CL_Model_CtxOk_weakenTop] >>
  `CL_Model_CtxOk L env m phi (d + 1) (ta1 :: Deltaa) ty` by
    metis_tac [CL_Model_CtxOk_weakenTop] >>
  PURE_REWRITE_TAC [CL_Model_CtxOk_def] >> conj_tac
  >- metis_tac [CL_Model_CtxOk_def] >>
  gen_tac >> disch_tac >> drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >>
  disch_then (fn th => REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC th)
  >- (qpat_x_assum `CL_Model_CtxOk _ _ _ _ (d + 1) _ body`
        (mp_tac o Q.SPEC `l` o CONJUNCT2 o REWRITE_RULE [CL_Model_CtxOk_def]) >> simp [])
  >- (fs [] >>
      `d + 1 - 1 - d = 0` by decide_tac >> simp [oEL_def] >>
      conj_tac >- metis_tac [CL_Expr_WScoped_fvarsBelow] >>
      `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
        metis_tac [CL_Model_EnvModel_acval_closed] >>
      `CL_Verify_denote m env phi (d + 1) ty = SOME (CL_Term_Term_lift ta2)` by
        (imp_res_tac CL_Verify_denote_weaken_top >> fs [CL_Term_Term_lift_def]) >>
      qexists_tac `CL_Term_Term_lift ta2` >> simp [CL_Semantics_interp_lift] >>
      conj_tac
      >- (rpt strip_tac >>
          `CL_Semantics_Sat L Deltaa (\j. rho (j + 1))` by
            (qspecl_then [`L:'V CL_SetTheory_ops`, `Deltaa`, `ta1`, `rho:num -> 'V`] mp_tac CL_Semantics_Sat_tail >> simp []) >>
          qpat_x_assum `!rho. _ ==> CL_Semantics_interp _ _ ta1 = _`
            (qspec_then `\j. rho (j + 1)` mp_tac) >> simp []) >>
      qspecl_then [`Deltaa`, `ta1`, `ta2`] mp_tac
        (MATCH_MP CL_Model_WellDenotedTy_hoist_lift
          (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >> simp []) >>
  qpat_x_assum `CL_Model_CtxOk _ _ _ _ (d + 1) _ ty`
    (mp_tac o Q.SPEC `l` o CONJUNCT2 o REWRITE_RULE [CL_Model_CtxOk_def]) >> simp []
QED

(* Lean: ConLeche.Model.CtxOk.openS  Model_CtxOkKit.lean:215 *)
Theorem CL_Model_CtxOk_openS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (ty:CL_Expr) (body:CL_Expr) (ta:CL_Term_Term).
          CL_Model_CtxOk L env m phi d Deltaa ty ==>
          CL_Model_CtxOk L env m phi d Deltaa body ==>
          CL_Verify_denote m env phi d ty = SOME ta ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta) ==>
          CL_Model_CtxOk L env m phi (d + 1) (ta :: Deltaa)
            (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)))
Proof
  metis_tac [CL_Model_CtxOk_openCongC]
QED

(* Lean: ConLeche.Model.CtxOk.open  Model_CtxOkKit.lean:228 *)
Theorem CL_Model_CtxOk_open:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (body:CL_Expr) (ty:CL_Expr) (ta:CL_Term_Term).
          CL_Model_CtxOk L env m phi d Deltaa body ==>
          CL_Model_CtxOk L env m phi d Deltaa ty ==>
          CL_Verify_denote m env phi d ty = SOME ta ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta) ==>
          CL_Model_CtxOk L env m phi (d + 1) (ta :: Deltaa)
            (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)))
Proof
  metis_tac [CL_Model_CtxOk_openS]
QED
