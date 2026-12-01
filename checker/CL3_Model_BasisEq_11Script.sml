Theory CL3_Model_BasisEq_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Basis_Names CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CLT_Kernel_Level CL_Semantics_Kit_1 CLT_Kernel_Basis_Eq CL_Verify_Level_1
  CLT_Kernel_Name CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CLT_Model_Env_Laws CLT_Semantics_WellDenoted
  CLT_Kernel_CoreDefs CL_SetTheory_Derive_Graphs_1 CLT_Term_Subst CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_Verify_EnvPreds CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote
  CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5
  CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
  CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13
  CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17
  CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21
  CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23 CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25
  CL3_Model_BasisQuot_26 CL3_Semantics_EqTower_1 CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Model_EqTower_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Semantics_BasisRules_1 CL3_Verify_EnvPreds_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2
  CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6 CL3_Model_BasisEq_7
  CL3_Model_BasisEq_8 CL3_Model_BasisEq_9 CL3_Model_BasisEq_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem rec_rule_shape[simp]:
  CL_Semantics_eqRecRule.ctor = CL_eqReflName /\
  CL_Semantics_eqRecRule.nfields = 0 /\
  CL_Semantics_eqRecRule.fire = CL_RecRuleFire_plain /\
  CL_ConstantInfo_name CL_eqRecA <> CL_eqReflName
Proof
  EVAL_TAC
QED

Theorem rec_ctor_lookup:
  CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
  CL_Env_findQ <|consts := CL_eqRecA :: env.consts; tables := env.tables|>
    CL_eqReflName =
  SOME (CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_eqReflA) 2 0 CL_eqName)
Proof
  `CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_eqReflA) 2 0 CL_eqName = CL_eqReflA`
    by EVAL_TAC >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `env` >> simp [CL_Env_findQ_cons] >>
  `CL_Env l l0 = <|consts := l; tables := l0|>` by simp [CL_Env_component_equality] >>
  asm_rewrite_tac []
QED

Theorem rec_fit_cons:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a::xs) rest <=>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
  CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) xs rest
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem rec_cons_eval[simp]:
  CL_Semantics_cons d (CL_Semantics_cons c (CL_Semantics_cons b (CL_Semantics_cons a rho))) 3 = a /\
  CL_Semantics_cons e (CL_Semantics_cons d (CL_Semantics_cons c (CL_Semantics_cons b (CL_Semantics_cons a rho)))) 4 = a
Proof
  EVAL_TAC
QED

(* Read the six fitted arguments at the domains of the recursor. *)
Theorem rec_fit_data:
  CL_SetTheory L ==>
  CL_Model_TeleFitPA L rho (CL_Model_eqRecTy psi) [x1;x2;x3;x4;x5;x6] rest ==>
  let A = CL_Semantics_interp L rho x1;
      a = CL_Semantics_interp L rho x2;
      M = CL_Semantics_interp L rho x3;
      mn = CL_Semantics_interp L rho x4;
      b = CL_Semantics_interp L rho x5;
      h = CL_Semantics_interp L rho x6
  in
    L.Mem A (CL_SetTheory_univ L (psi CL_uN)) /\
    L.Mem a A /\
    L.Mem M (CL_Model_eqRecMotiveSpace L (psi CL_u1N) A a) /\
    L.Mem mn (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)) /\
    L.Mem b A /\
    L.Mem h (CL_SetTheory_eqv L a b)
Proof
  strip_tac >>
  simp [CL_Model_eqRecTy_def, rec_fit_cons,
        List.nth (CONJUNCTS CL_Term_Term_inst_def, 5)] >>
  strip_tac >>
  gvs [CL_Semantics_interp_inst0, CL_Model_interp_inst_cons1,
       CL_Model_interp_inst_cons2, CL_Model_interp_inst_cons3,
       CL_Model_interp_inst_cons4, CL_Semantics_interp_def,
       CL_Semantics_cons_def, CL_Model_eqRecMotiveTy_data, CL_Model_eqRecMinorTy_data] >>
  qpat_assum `CL_SetTheory L` (fn h =>
    qspecl_then [`psi`,`4`,`3`,`0`,
      `CL_Semantics_cons (CL_Semantics_interp L rho x5)
        (CL_Semantics_cons (CL_Semantics_interp L rho x4)
          (CL_Semantics_cons (CL_Semantics_interp L rho x3)
            (CL_Semantics_cons (CL_Semantics_interp L rho x2)
              (CL_Semantics_cons (CL_Semantics_interp L rho x1) rho))))`,
      `CL_Semantics_interp L rho x1`, `CL_Semantics_interp L rho x2`, `CL_Semantics_interp L rho x5`]
      mp_tac (MATCH_MP CL_Model_eqSpine_interp h)) >>
  simp [CL_Semantics_cons_def] >> strip_tac >> gvs []
QED

fun rec_apply_fibre f a =
  qpat_assum `CL_SetTheory L` (fn h =>
    qpat_assum (`L.Mem (CL_Semantics_interp L rho (` @ f @ `)) (CL_SetModel_piV L _ _)`)
      (fn hm =>
        let val p = rand (concl hm)
            val th = Q.SPECL [`rho`,f,a,[ANTIQUOTE (rand (rator p))],[ANTIQUOTE (rand p)]]
                       (MATCH_MP CL_Model_WellDenoted_app_fibre h)
        in
          mp_tac th >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then (strip_assume_tac o SIMP_RULE (srw_ss ()) [])
        end));

(* The major premise has the same fitted argument on the firing side.
   Its representation as a constructor application is immaterial here. *)
Theorem rec_fire_transport:
  CL_SetTheory L ==>
  CL_Model_TeleFitPA L rho (CL_Model_eqRecTy psi) [x1;x2;x3;x4;x5;x6] rest ==>
  CL_Semantics_interp L rho
    (CL_Term_Term_mkAppN (CL_Semantics_eqRecValT psi) [x1;x2;x3;x4;x5;x6]) =
  CL_Semantics_interp L rho
    (CL_Term_Term_mkAppN (CL_Model_eqRecRa psi) [x1;x2;x3;x4]) /\
  ((!x. MEM x [x1;x2;x3;x4;x5] ==> CL_Semantics_WellDenoted L rho x) ==>
   CL_Semantics_WellDenoted L rho
     (CL_Term_Term_mkAppN (CL_Model_eqRecRa psi) [x1;x2;x3;x4]))
Proof
  strip_tac >> strip_tac >> drule_all_then (strip_assume_tac o SIMP_RULE (srw_ss ()) [LET_THM]) rec_fit_data >>
  simp [CL_Term_Term_mkAppN_def] >> conj_tac
  >- asm_simp_tac (srw_ss ()) [CL_Semantics_interp_def,
       GSYM CL_Model_eqRecRaTower_eq, CL_Model_eqRecRaTower_app6, CL_Model_eqRecRa_app4] >>
  simp [DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  qpat_assum `CL_SetTheory L` (fn h =>
    qspecl_then [`psi`,`rho`] (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_eqRecRaSpace_def])
      (MATCH_MP CL_Model_eqRecRa_data h)) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    assume_tac (GEN_ALL (MATCH_MP CL_SetTheory_IsTy_univ h))) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    assume_tac (GEN_ALL (MATCH_MP CL_SetTheory_IsTy_of_mem_univ h))) >>
  `CL_SetTheory_IsTy L (CL_SetTheory_univ L (psi CL_uN))` by metis_tac [] >>
  `CL_SetTheory_IsTy L (CL_Semantics_interp L rho x1)` by metis_tac [] >>
  `CL_SetTheory_IsTy L
    (CL_Model_eqRecMotiveSpace L (psi CL_u1N) (CL_Semantics_interp L rho x1)
      (CL_Semantics_interp L rho x2))` by
    asm_simp_tac (srw_ss ()) [CL_Model_eqRecMotiveSpace_def, CL_SetModel_IsTy_piV] >>
  `CL_SetTheory_IsTy L
    (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho x3)
      (CL_Semantics_interp L rho x2)) (CL_SetTheory_pt L))` by
    (qpat_assum `CL_SetTheory L` (fn h =>
      drule_all_then strip_assume_tac
        (Q.SPEC `psi` (MATCH_MP CL_Model_eqRecMinorTy_data h))) >>
     metis_tac []) >>
  rec_apply_fibre `CL_Model_eqRecRa psi` `x1` >>
  rec_apply_fibre `CL_Term_Term_app (CL_Model_eqRecRa psi) x1` `x2` >>
  rec_apply_fibre `CL_Term_Term_app (CL_Term_Term_app (CL_Model_eqRecRa psi) x1) x2` `x3` >>
  rec_apply_fibre `CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_eqRecRa psi) x1) x2) x3` `x4` >>
  first_assum ACCEPT_TAC
QED

val rec_expand_lengths = map (GSYM o numLib.REDUCE_CONV)
  [``SUC 0``, ``SUC 1``, ``SUC 2``, ``SUC 3``, ``SUC 4``];

Theorem rec_length5:
  LENGTH l = 5 ==> ?x1 x2 x3 x4 x5. l = [x1;x2;x3;x4;x5]
Proof
  PURE_REWRITE_TAC (LENGTH_EQ_NUM :: rec_expand_lengths) >> rpt strip_tac >> gvs []
QED

Theorem rec_length2:
  LENGTH l = 2 ==> ?x1 x2. l = [x1;x2]
Proof
  PURE_REWRITE_TAC (LENGTH_EQ_NUM :: rec_expand_lengths) >> rpt strip_tac >> gvs []
QED

fun rec_use_row th =
  qpat_assum `CL_SetTheory L` (fn h =>
    qpat_assum `CL_Model_EnvModel L env m` (fn hm =>
      mp_tac (MATCH_MP (Q.SPECL [`env`,`m`] (MATCH_MP th h)) hm))) >>
  disch_then (qspec_then `m2` mp_tac) >>
  ntac 6 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `phi` ACCEPT_TAC);

fun rec_denote th =
  qpat_assum `!ks us ph d e. CL_Verify_denote _ _ _ _ (CL_Expr_instantiateLevelParams ks us e) = _`
    (fn h => REWRITE_TAC [h]) >>
  qpat_assum `m2 = CL_Verify_acvalWith _ _ _` (fn h => REWRITE_TAC [h]) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    asm_simp_tac (srw_ss ()) [MATCH_MP th h]);

(* Lean: ConLeche.Model.eqRecLaw  Model_BasisEq.lean:1167 *)
Theorem CL_Model_eqRecLaw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
          (!(psi:CL_Name -> num). m CL_eqName psi = CL_Semantics_eqValT psi) ==>
          (!(psi:CL_Name -> num). m CL_eqReflName psi = CL_Semantics_eqReflValT psi) ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) CL_Semantics_eqRecValT ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleLaw L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_name CL_eqRecA)
               (CL_ConstantInfo_toConstantVal CL_eqRecA)
               5
               4
               T
               CL_Semantics_eqRecRule)))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_Model_RecRuleLaw_def] >>
  conj_tac >- simp [] >>
  reverse conj_tac
  >- (conj_tac >- rec_use_row CL_Model_eqRecExtra >> rec_use_row CL_Model_eqRecFit) >>
  rpt strip_tac >>
  qabbrev_tac `psi = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_eqRecA).levelParams us` >>
  `CL_Model_AcvalParamsAt <|consts := CL_eqRecA :: env.consts; tables := env.tables|> m2` by
    fs [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def] >>
  drule_then assume_tac CL_Model_denote_instLevels >>
  qexists_tac `CL_Model_eqRecRa psi` >>
  conj_tac >- (unabbrev_all_tac >> rec_denote CL_Model_denote_eqRec_rhs) >>
  conj_tac >- metis_tac [CL_Model_eqRecRa_data] >>
  conj_tac >- simp [] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  drule_then assume_tac rec_ctor_lookup >>
  `TVa = CL_Model_eqRecTy psi` by
    (qpat_assum `CL_Verify_denote _ _ _ _ (CL_Expr_instantiateLevelParams _ _
      (CL_ConstantInfo_toConstantVal CL_eqRecA).type) = SOME TVa` mp_tac >>
     unabbrev_all_tac >> rec_denote CL_Model_denote_eqRecA_type) >>
  `m2 (CL_ConstantInfo_name CL_eqRecA) psi = CL_Semantics_eqRecValT psi` by
    (qpat_assum `m2 = CL_Verify_acvalWith _ _ _` (fn h => REWRITE_TAC [h]) >> simp [CL_Verify_acvalWith_self]) >>
  qpat_x_assum `m2 = CL_Verify_acvalWith _ _ _` kall_tac >>
  gvs [] >>
  drule_then strip_assume_tac rec_length5 >> drule_then strip_assume_tac rec_length2 >>
  gvs [] >>
  drule_all_then strip_assume_tac rec_fire_transport >>
  gvs [DISJ_IMP_THM, FORALL_AND_THM]
QED
