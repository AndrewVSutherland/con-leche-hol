Theory CL3_Model_DivModCert_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Verify_Denote_VClosed CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Term_Syntax CL_Verify_Denote_VClosed_1 CLT_SetTheory_Derive_Pt
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CLT_Term_Subst CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT3_Kernel_Checker
  CLT_Model_Env_EnvModel CLT_Verify_Shift CL_Model_Env_EnvModel_1 CLT3_Kernel_CoreDefs CLT_Model_Currency
  CLT_Kernel_Level CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Semantics_DivModEval_1 CL3_Model_Claims_1 CL3_Kernel_Checker_1 CL3_Kernel_TypeChecker_1
  CL3_SetTheory_Derive_Pt_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_SetTheory_Derive_Univ_1 CL3_Verify_DivModInv_1 CL3_Model_Env_Laws_1 CL3_Model_DivModCert_1
  CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4 CL3_Model_DivModCert_5
  CL3_Model_DivModCert_6 CL3_Model_DivModCert_7 CL3_Model_DivModCert_8 CL3_Model_DivModCert_9
  CL3_Model_DivModCert_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


fun dm2_spec [] th = th
  | dm2_spec (q::qs) th =
      if boolSyntax.is_forall (concl th) then dm2_spec qs (Q.SPEC q th)
      else DISCH (#1 (boolSyntax.dest_imp (concl th))) (dm2_spec (q::qs) (UNDISCH th));

fun dm2_fold name = first_assum (fn th =>
  let
    val eq = REWRITE_RULE [markerTheory.Abbrev_def] th
    val (lhs, _) = boolSyntax.dest_eq (concl eq)
  in
    if #1 (dest_var lhs) = name then PURE_REWRITE_TAC [GSYM eq] else NO_TAC
  end handle HOL_ERR _ => NO_TAC);

Theorem dm2_guard_syntax:
  !c v u1 u2 b.
    ~CL_Expr_hasFvar v /\ CL_Expr_looseBVarsBounded 0 v /\
    CL_Semantics_dmLeavesOk u1 /\ CL_Semantics_dmLeavesOk u2 /\
    CL_Expr_looseBVarsBounded 0 u1 /\ CL_Expr_looseBVarsBounded 0 u2 /\
    (!d. 2 <= d ==> CL_Expr_WScoped d u1) /\
    (!d. 2 <= d ==> CL_Expr_WScoped d u2) ==>
    CL_Semantics_dmLeavesOk (CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) u1) u2)) (CL_Expr_const b [])) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c v (CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) u1) u2)) (CL_Expr_const b []))) /\
    (!d. 2 <= d ==> CL_Expr_WScoped d (CL_Expr_substConst0 c v (CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) u1) u2)) (CL_Expr_const b []))))
Proof
  rpt strip_tac
  >- fs [CL_Semantics_dmLeavesOk_def, CL_Expr_fvarLeaves_def, EVERY_APPEND]
  >- (irule CL_Semantics_looseBVarsBounded_substConst0 >> simp [CL_Expr_looseBVarsBounded_def])
  >> irule CL_Model_wscoped_substConst0 >> simp [CL_Expr_WScoped_def]
  >> metis_tac []
QED

Theorem dm2_guard_read:
  !(L:'V CL_SetTheory_ops) env mp c A v psi u1 u2 b rho0 d.
    CL_SetTheory L /\ CL_Model_EnvModel L env (FST mp) /\
    CL_Model_EnvModelM L env (FST mp) (SND mp) /\
    CL_Model_DmFrame L env (FST mp) c A v psi /\ CL_Model_EqLaw L env (FST mp) /\
    (b = CL_boolTrueName \/ b = CL_boolFalseName) /\
    CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) u1 /\
    CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) u2 ==>
    ?ga. CL_Verify_denote (FST mp) env psi d (CL_Expr_substConst0 c v (CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) u1) u2)) (CL_Expr_const b []))) = SOME ga /\
      !rho. L.Mem (rho (d - 1 - 0)) (CL_Semantics_interp L rho0 (FST mp CL_natName psi)) /\
            L.Mem (rho (d - 1 - 1)) (CL_Semantics_interp L rho0 (FST mp CL_natName psi)) ==>
        CL_Semantics_WellDenoted L rho ga /\
        CL_Semantics_interp L rho ga =
          CL_SetTheory_eqv L
            (CL_SetTheory_app L
              (CL_SetTheory_app L (CL_Semantics_interp L rho0 (CL_Model_dmLeaf L env (FST mp) c A psi CL_natBleName))
                (CL_Semantics_dmEvalV L (\n. CL_Semantics_interp L rho0 (CL_Model_dmLeaf L env (FST mp) c A psi n)) (rho (d - 1 - 0)) (rho (d - 1 - 1)) u1))
              (CL_Semantics_dmEvalV L (\n. CL_Semantics_interp L rho0 (CL_Model_dmLeaf L env (FST mp) c A psi n)) (rho (d - 1 - 0)) (rho (d - 1 - 1)) u2))
            (CL_Semantics_interp L rho0 (CL_Model_dmLeaf L env (FST mp) c A psi b))
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (SIMP_RULE bool_ss [AND_IMP_INTRO] (dm2_spec [`L`, `env`, `mp`, `c`, `A`, `v`, `psi`, `u1`, `u2`, `b`, `rho0`, `d`] CL_Model_dmGuardSpine)) >>
  impl_tac >- fs [] >> strip_tac >> qexists_tac `ga` >> asm_rewrite_tac [] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!rho. _` (qspec_then `rho` mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  `!n. CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n) =
       CL_Semantics_interp L rho0 (CL_Model_dmLeaf L env (FST mp) c A psi n)` by
    fs [CL_Model_DmFrame_def] >>
  asm_rewrite_tac []
QED

Theorem dm2_cons_tail:
  CL_Semantics_cons x rho (j + 1) = rho j /\
  CL_Semantics_cons x rho (j + (SUC i + 1)) = rho (j + (i + 1))
Proof
  simp [ADD_CLAUSES, GSYM ADD1, CL_Semantics_cons_def]
QED

Theorem dm2_sat_cons:
  L.Mem x (CL_Semantics_interp L rho h) /\ CL_Semantics_Sat L hs rho ==>
  CL_Semantics_Sat L (h::hs) (CL_Semantics_cons x rho)
Proof
  rw [CL_Semantics_Sat_def] >> Cases_on `i` >>
  fs [oEL_def, dm2_cons_tail, ETA_THM, CL_Semantics_cons_def] >> first_x_assum (drule_then mp_tac) >> simp [AC ADD_ASSOC ADD_COMM]
QED

Theorem dm2_sat_intro:
  !(L:'V CL_SetTheory_ops) h2 h1 na pt yy xx rho.
    L.Mem pt (CL_Semantics_interp L (CL_Semantics_cons pt (CL_Semantics_cons yy (CL_Semantics_cons xx rho))) h2) /\
    L.Mem pt (CL_Semantics_interp L (CL_Semantics_cons yy (CL_Semantics_cons xx rho)) h1) /\
    L.Mem yy (CL_Semantics_interp L (CL_Semantics_cons xx rho) na) /\
    L.Mem xx (CL_Semantics_interp L rho na) ==>
    CL_Semantics_Sat L [h2; h1; na; na]
      (CL_Semantics_cons pt (CL_Semantics_cons pt (CL_Semantics_cons yy (CL_Semantics_cons xx rho))))
Proof
  rpt strip_tac >> rpt (irule dm2_sat_cons >> asm_rewrite_tac []) >>
  simp [CL_Semantics_Sat_def, oEL_def]
QED

(* Lean: ConLeche.Model.dmClause2  Model_DivModCert.lean:1351 *)
Theorem CL_Model_dmClause2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_EqLaw L env (FST mp) ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             (?(ea:CL_Term_Term). CL_Verify_denote (FST mp) env psi d e = SOME ea)) ==>
          CL_Model_InferReads L env (FST mp) psi FF ==>
          CL_Model_InferClaim L env (FST mp) psi FF ==>
          CL_Model_DefEqClaim L env (FST mp) psi FF ==>
          (!(rho:num -> 'V) (xx:'V) (yy:'V).
             L.Mem xx (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
             L.Mem yy (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
             (!(t1:CL_Expr) (t2:CL_Expr) (s1:CL_Expr) (s2:CL_Expr) (lhs:CL_Expr) (rhs:CL_Expr) (proof:CL_Expr) (bn:CL_Name) (cn:CL_Name).
                bn = CL_boolTrueName \/ bn = CL_boolFalseName ==>
                cn = CL_boolTrueName \/ cn = CL_boolFalseName ==>
                CL_CertRunFacts CL_CheckMode_verified env FF c value'
                  ([CL_Expr_app
                      (CL_Expr_app
                         (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                            (CL_Expr_const CL_boolName []))
                         (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2))
                      (CL_Expr_const bn []);
                    CL_Expr_app
                      (CL_Expr_app
                         (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                            (CL_Expr_const CL_boolName []))
                         (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) s1) s2))
                      (CL_Expr_const cn [])],
                   CL_Expr_app
                     (CL_Expr_app
                        (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                           (CL_Expr_const CL_natName []))
                        lhs)
                     rhs)
                  proof ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t1 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t2 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) s1 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) s2 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) lhs ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) rhs ==>
                CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi CL_natBleName))
                     (CL_Semantics_dmEvalV L
                        (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                        xx
                        yy
                        t1))
                  (CL_Semantics_dmEvalV L
                     (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                     xx
                     yy
                     t2) =
                  CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi bn) ==>
                CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi CL_natBleName))
                     (CL_Semantics_dmEvalV L
                        (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                        xx
                        yy
                        s1))
                  (CL_Semantics_dmEvalV L
                     (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                     xx
                     yy
                     s2) =
                  CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi cn) ==>
                CL_Semantics_dmEvalV L
                  (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                  xx
                  yy
                  lhs =
                  CL_Semantics_dmEvalV L
                    (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                    xx
                    yy
                    rhs))))
Proof

  rpt (gen_tac ORELSE disch_tac) >>
  `~CL_Expr_hasFvar value' /\ CL_Expr_looseBVarsBounded 0 value'` by fs [CL_Model_DmFrame_def] >>
  qabbrev_tac `P = CL_Expr_substConstAll c value' proof` >>
  qabbrev_tac `g1 = CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2)) (CL_Expr_const bn [])` >>
  qabbrev_tac `g2 = CL_Expr_app (CL_Expr_app (CL_Expr_app
      (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) s1) s2)) (CL_Expr_const cn [])` >>
  `~CL_Expr_hasFvar P /\ CL_Expr_looseBVarsBounded 0 P` by
    (qpat_x_assum `CL_CertRunFacts _ _ _ _ _ _ _` mp_tac >>
     simp [CL_CertRunFacts_def, CL_divModCertGuard_def, Abbr `P`]) >>
  `!n phi k. CL_Term_Term_liftN k (FST mp n phi) 0 = FST mp n phi` by
    (rpt gen_tac >> irule CL_Term_Term_liftN_eq_self >>
     fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]) >>
  `!r. CL_Semantics_interp L r (FST mp CL_natName psi) =
          CL_Semantics_interp L rho (FST mp CL_natName psi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  `!n r. CL_Semantics_interp L r (CL_Model_dmLeaf L env (FST mp) c A psi n) =
         CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n)` by
    fs [CL_Model_DmFrame_def] >>
  qabbrev_tac `a = CL_Expr_substConst0 c value' g1` >>
  qabbrev_tac `b = CL_Expr_substConst0 c value' g2` >>
  `CL_Semantics_dmLeavesOk g1 /\ CL_Expr_looseBVarsBounded 0 a /\
   !d. 2 <= d ==> CL_Expr_WScoped d a` by
    (unabbrev_all_tac >> metis_tac [dm2_guard_syntax, CL_Model_dmNatFrag_syntax]) >>
  `CL_Semantics_dmLeavesOk g2 /\ CL_Expr_looseBVarsBounded 0 b /\
   !d. 2 <= d ==> CL_Expr_WScoped d b` by
    (unabbrev_all_tac >> metis_tac [dm2_guard_syntax, CL_Model_dmNatFrag_syntax]) >>
  mp_tac (Q.SPECL [`L`, `env`, `mp`, `c`, `A`, `value'`, `psi`, `t1`, `t2`, `bn`, `rho`, `2`] dm2_guard_read) >>
  impl_tac >- asm_rewrite_tac [] >>
  dm2_fold "g1" >> dm2_fold "a" >> simp [] >>
  disch_then (qx_choose_then `h1` strip_assume_tac) >>
  mp_tac (Q.SPECL [`L`, `env`, `mp`, `c`, `A`, `value'`, `psi`, `s1`, `s2`, `cn`, `rho`, `3`] dm2_guard_read) >>
  impl_tac >- asm_rewrite_tac [] >>
  dm2_fold "g2" >> dm2_fold "b" >> simp [] >>
  disch_then (qx_choose_then `h2` strip_assume_tac) >>
  mp_tac (Q.SPECL [`L`, `env`, `mp`, `c`, `A`, `value'`, `psi`, `t1`, `t2`, `bn`, `rho`, `4`] dm2_guard_read) >>
  impl_tac >- asm_rewrite_tac [] >>
  dm2_fold "g1" >> dm2_fold "a" >> simp [] >>
  disch_then (qx_choose_then `h4a` strip_assume_tac) >>
  mp_tac (Q.SPECL [`L`, `env`, `mp`, `c`, `A`, `value'`, `psi`, `s1`, `s2`, `cn`, `rho`, `4`] dm2_guard_read) >>
  impl_tac >- asm_rewrite_tac [] >>
  dm2_fold "g2" >> dm2_fold "b" >> simp [] >>
  disch_then (qx_choose_then `h4b` strip_assume_tac) >>
  `!n phi k. CL_Term_Term_liftN 1 (FST mp n phi) k = FST mp n phi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `CL_Verify_denote (FST mp) env psi 4 a = SOME (CL_Term_Term_liftN 2 h1 0)` by
    (mp_tac (dm2_spec [`env`, `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`, `psi`, `2`, `2`, `a`, `h1`] CL_Model_denotePLift) >> simp []) >>
  `CL_Verify_denote (FST mp) env psi 4 b = SOME (CL_Term_Term_liftN 1 h2 0)` by
    (mp_tac (dm2_spec [`env`, `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`, `psi`, `3`, `1`, `b`, `h2`] CL_Model_denotePLift) >> simp []) >>
  `h4a = CL_Term_Term_liftN 2 h1 0 /\ h4b = CL_Term_Term_liftN 1 h2 0` by metis_tac [SOME_11] >>
  qpat_x_assum `h4a = _` SUBST_ALL_TAC >> qpat_x_assum `h4b = _` SUBST_ALL_TAC >>
  qabbrev_tac `na = FST mp CL_natName psi` >>
  qabbrev_tac `Delta = [h2; h1; na; na]` >>
  qabbrev_tac `pt = CL_SetTheory_pt L` >>
  qabbrev_tac `r2 = CL_Semantics_cons yy (CL_Semantics_cons xx rho)` >>
  qabbrev_tac `r3 = CL_Semantics_cons pt r2` >>
  qabbrev_tac `r4 = CL_Semantics_cons pt r3` >>
  `r2 1 = xx /\ r2 0 = yy /\ r3 2 = xx /\ r3 1 = yy /\ r4 3 = xx /\ r4 2 = yy` by
    (simp [Abbr `r4`, Abbr `r3`, Abbr `r2`] >> EVAL_TAC) >>
  `CL_Semantics_Sat L Delta r4` by (
    mp_tac (Q.SPECL [`L`, `h2`, `h1`, `na`, `pt`, `yy`, `xx`, `rho`] dm2_sat_intro) >>
    dm2_fold "r2" >> dm2_fold "r3" >> dm2_fold "r4" >> dm2_fold "Delta" >>
    impl_tac >- (rpt conj_tac
     >- (qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted L r h2 /\ _`
           (qspec_then `r3` mp_tac) >>
         simp [] >> strip_tac >>
         fs [Abbr `pt`, CL_SetTheory_pt_mem_eqv_self])
     >- (qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted L r h1 /\ _`
           (qspec_then `r2` mp_tac) >>
         simp [] >> strip_tac >>
         fs [Abbr `pt`, CL_SetTheory_pt_mem_eqv_self])
     >> simp []) >> simp []) >>
  qabbrev_tac `E = CL_divModCertApplied P [a; b]` >>
  `CL_Expr_WScoped 4 E /\ CL_Expr_looseBVarsBounded 0 E` by
    (simp [Abbr `E`] >> irule CL_Semantics_dmApplied2_frame >> simp []) >>
  `!l. MEM l (CL_Expr_fvarLeaves E) ==>
      l = (0, CL_Expr_const CL_natName []) \/ l = (1, CL_Expr_const CL_natName []) \/
      l = (2,a) \/ l = (3,b)` by (
    `CL_Semantics_dmLeavesOk a /\ CL_Semantics_dmLeavesOk b` by
       (simp [Abbr `a`, Abbr `b`] >> metis_tac [CL_Semantics_dmLeavesOk_substConst0]) >>
    simp [Abbr `E`] >> metis_tac [CL_Semantics_divModCertApplied_mem2, CL_Semantics_dmLeavesOk_mem]) >>
  `CL_Expr_LeavesBounded E` by (
    rw [CL_Expr_LeavesBounded_def] >>
    res_tac >> gvs [CL_Expr_looseBVarsBounded_def]) >>
  `CL_Verify_denote (FST mp) env psi 4 (CL_Expr_const CL_natName []) = SOME na` by
    (simp [Abbr `na`] >> metis_tac [CL_Model_DmFrame_readNat]) >>
  `!r. CL_Model_WellDenotedTy L r na` by (
    fs [Abbr `na`, CL_Model_WellDenotedTy_def, CL_Model_EnvModel_def, CL_Model_DmFrame_def] >>
    metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `!r. CL_Semantics_Sat L Delta r ==> L.Mem (r 3) (CL_Semantics_interp L rho na) /\
                                     L.Mem (r 2) (CL_Semantics_interp L rho na)` by (
    rpt gen_tac >> disch_tac >>
    mp_tac (dm2_spec [`L`, `env`, `mp`, `psi`, `Delta`, `r`, `rho`] CL_Model_dmSat_slots) >>
    simp [Abbr `Delta`, Abbr `na`, CL_List_getD_def, CL_Option_getD_def, oEL_THM, numeralTheory.numeral_suc]) >>
  `!r. CL_Semantics_Sat L Delta r ==> CL_Model_WellDenotedTy L r (CL_Term_Term_liftN 2 h1 0)` by (
    gen_tac >> disch_tac >> rewrite_tac [CL_Model_WellDenotedTy_def] >>
    qpat_assum `!r. _ ==> CL_Semantics_WellDenoted L r (CL_Term_Term_liftN 2 h1 0) /\ _`
      (qspec_then `r` mp_tac) >>
    qpat_assum `!r. CL_Semantics_Sat L Delta r ==> L.Mem (r 3) _ /\ _`
      (qspec_then `r` mp_tac) >> simp [CL_SetTheory_IsTy_eqv]) >>
  `!r. CL_Semantics_Sat L Delta r ==> CL_Model_WellDenotedTy L r (CL_Term_Term_liftN 1 h2 0)` by (
    gen_tac >> disch_tac >> rewrite_tac [CL_Model_WellDenotedTy_def] >>
    qpat_assum `!r. _ ==> CL_Semantics_WellDenoted L r (CL_Term_Term_liftN 1 h2 0) /\ _`
      (qspec_then `r` mp_tac) >>
    qpat_assum `!r. CL_Semantics_Sat L Delta r ==> L.Mem (r 3) _ /\ _`
      (qspec_then `r` mp_tac) >> simp [CL_SetTheory_IsTy_eqv]) >>
  `!k. CL_Term_Term_liftN k na 0 = na` by simp [Abbr `na`] >>
  `CL_Expr_fvarsBelow 2 a /\ CL_Expr_fvarsBelow 3 b` by
    (conj_tac >> irule CL_Expr_WScoped_fvarsBelow >> simp []) >>
  `CL_Model_CtxOk L env (FST mp) psi 4 Delta E` by (
    irule CL_Model_ctxOk_pinnedLift >> asm_rewrite_tac [] >>
    conj_tac >- (
      gen_tac >> disch_tac >>
      qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves E) ==> _` drule >> strip_tac >>
      gvs [CL_Expr_fvarsBelow_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, Abbr `Delta`]) >>
    simp [Abbr `Delta`]) >>
  `LENGTH Delta = 4 /\ CL_List_getD Delta 3 CL_Term_instInhabitedTerm = na /\
     CL_List_getD Delta 2 CL_Term_instInhabitedTerm = na` by
    simp [Abbr `Delta`, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  mp_tac (dm2_spec [`L`, `env`, `FF`, `mp`, `c`, `A`, `value'`, `psi`, `[g1;g2]`, `lhs`, `rhs`, `proof`, `Delta`, `r4`] CL_Model_dmStmtEq) >>
  dm2_fold "na" >> simp [] >>
  dm2_fold "P" >> dm2_fold "a" >> dm2_fold "b" >> dm2_fold "E" >> simp []
QED
