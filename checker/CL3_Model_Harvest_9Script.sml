Theory CL3_Model_Harvest_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Error
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CL_Semantics_WellDenoted_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Model_Env_Laws CLT_Term_Subst CLT_Kernel_Level CLT_Semantics_Sat CLT_Verify_Denote_VClosed
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CL_Verify_Denote_Closed_1
  CL_Verify_Denote_Shift_3 CLT_Verify_EnvWF CL_Kernel_Name_1 CL_SetTheory_Derive_Pt_2 CLT_Verify_Shift
  CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL3_Model_ReduceOps_1
  CL3_Model_ReduceOps_2 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_EnvGuards_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Env_LeafInterp_1 CL3_Model_Env_LeafInterp_2 CL3_Model_Env_LeafInterp_3 CL3_Semantics_Interp_1
  CL3_Model_Capstone_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
  CL3_Model_RecRulesCons_5 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1
  CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Model_Env_Laws_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Rules_Recompose_1
  CL3_Semantics_DeclRun_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Reading_Levels_1 CL3_Model_CtxOkKit_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Harvest_1 CL3_Model_Harvest_2
  CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7
  CL3_Model_Harvest_8 CL3_Verify_Extend_Sibs_1 CL_Verify_Denote_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem opaque_core_model:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  CL_Model_ConsHead env c0 A /\
  (!p q. (!n. MEM n (CL_ConstantInfo_toConstantVal c0).levelParams ==> p n = q n) ==> A p = A q) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
     (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  strip_tac >> fs [CL_Model_ConsHead_def, CL_Model_EnvModel_def] >>
  rpt conj_tac
  >- (rw [CL_Verify_acvalWith_def] >> simp [])
  >- (mp_tac (Q.SPECL [`env`,`m`,`CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A`,`c0`]
           CL_Model_basisPinnedTT_consFresh) >>
      simp [FUN_EQ_THM, CL_Verify_acvalWith_def] >> metis_tac [])
  >- metis_tac [CL_Verify_ProjOkT_cons]
  >- metis_tac [CL_RecCtorsStored_cons]
  >- (mp_tac (Q.SPECL [`m`,`env`,`c0`,`A`] CL_Verify_acvalWith_params) >> simp [])
  >- (rw [CL_Verify_acvalWith_def] >> simp [])
QED

Theorem opaque_closed_rows:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_InferReads L env m psi FF /\ CL_Model_InferClaim L env m psi FF /\
  CL_inferTypeCore CL_CheckMode_verified F env FF 0 e = CL_Except_ok t /\
  CL_Expr_WScoped 0 e /\ CL_Expr_looseBVarsBounded 0 e /\
  CL_Expr_LeavesBounded e /\ CL_Expr_fvarLeaves e = [] /\
  CL_Verify_denote m env psi 0 e = SOME ea ==>
  ?ta. CL_Verify_denote m env psi 0 t = SOME ta /\
       (!rho. CL_Semantics_WellDenoted L rho ea) /\
       (!rho. CL_Model_WellDenotedTy L rho ta) /\
       (!rho. L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))
Proof
  strip_tac >>
  `CL_Model_CtxOk L env m psi 0 [] e` by metis_tac [CL_Model_CtxOk_nil] >>
  qpat_x_assum `CL_Model_InferReads _ _ _ _ _` (mp_tac o
     Q.SPECL [`0`,`e`,`t`,`[]`,`ea`] o REWRITE_RULE [CL_Model_InferReads_def]) >>
  simp [] >> disch_then (qx_choose_then `ta` assume_tac) >>
  qexists_tac `ta` >> simp [] >>
  qpat_x_assum `CL_Model_InferClaim _ _ _ _ _` (mp_tac o
     Q.SPECL [`0`,`e`,`t`,`[]`] o REWRITE_RULE [CL_Model_InferClaim_def]) >>
  simp [CL_Semantics_Sat_nil] >> disch_then (mp_tac o Q.SPECL [`ea`,`ta`]) >>
  simp [CL_Semantics_Sat_nil]
QED

(* Instantiate the installation lemmas with the current model and set theory. *)
fun opaque_model_step lemma args =
  qpat_x_assum `CL_SetTheory _` (fn hL =>
    qpat_x_assum `CL_Model_EnvModel _ _ (FST _)` (fn hM =>
      qpat_x_assum `CL_Model_EnvModelM _ _ (FST _) (SND _)` (fn hMM =>
        let val model_args = snd (strip_comb (concl hMM))
            val env = List.nth (model_args, 1)
            val mp = rand (List.nth (model_args, 2))
            val step = MATCH_MP (SPECL [env, mp] (MATCH_MP lemma hL)) (CONJ hM hMM)
        in map_every assume_tac [hL,hM,hMM] >> mp_tac (Q.SPECL args step) end)));

fun opaque_base_step lemma args =
  qpat_x_assum `CL_SetTheory _` (fn hL =>
    qpat_x_assum `CL_Model_EnvModel _ _ (FST _)` (fn hM =>
      let val argsM = snd (strip_comb (concl hM))
          val step = MATCH_MP (SPECL (tl argsM) (MATCH_MP lemma hL)) hM
      in map_every assume_tac [hL,hM] >> mp_tac (Q.SPECL args step) end));

(* Lean: ConLeche.Model.harvestOpaque  Model_Harvest.lean:1098 *)
Theorem CL_Model_harvestOpaque:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (value:CL_Expr) (env2:CL_Env).
          CL_Semantics_DeclOpaqueRun FF env cv value env2 ==>
          CL_EnvWF env2 ==>
          ~MEM cv.name CL_reservedBasisNames ==>
          CL_Model_CoverStepLeaf L env mp env2 cv.name (CL_Model_SemPropType L (FST mp) env cv.type)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >>
  fs [CL_Semantics_DeclOpaqueRun_def, CL_Semantics_ConstantValRun_def,
      CL_Semantics_ValueFrontRun_def, IS_NONE_EQ_NONE] >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >> gvs [] >>
  `CL_EnvWF env /\ (!n psi. CL_Term_Term_Closed (FST mp n psi))` by
    fs [CL_Model_EnvModel_def] >>
  `!e. ~CL_Expr_hasFvar e ==> CL_Expr_WScoped 0 e /\
       CL_Expr_fvarLeaves e = [] /\ CL_Expr_LeavesBounded e` by
    (rpt strip_tac >> imp_res_tac CL_Expr_WScoped_of_not_hasFvar >>
     imp_res_tac CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
     simp [CL_Expr_LeavesBounded_def]) >>
  `CL_Expr_WScoped 0 value /\ CL_Expr_fvarLeaves value = [] /\ CL_Expr_LeavesBounded value /\
   CL_Expr_WScoped 0 cv.type /\ CL_Expr_fvarLeaves cv.type = [] /\ CL_Expr_LeavesBounded cv.type` by metis_tac [] >>
  `CL_Expr_WScoped 0 vtype /\ CL_Expr_looseBVarsBounded 0 vtype /\
   CL_Expr_fvarLeaves vtype = [] /\ CL_Expr_LeavesBounded vtype` by
    (rpt conj_tac
     >- metis_tac [CL_inferTypeCore_WScoped]
     >- metis_tac [CL_inferTypeCore_looseBVars]
     >- (Cases_on `CL_Expr_fvarLeaves vtype` >> simp [] >>
         metis_tac [CL_inferTypeCore_fvarLeaves, MEM])
     >- (rw [CL_Expr_LeavesBounded_def] >> metis_tac [CL_inferTypeCore_fvarLeaves, MEM])) >>
  `!psi. CL_Model_Rules_RulesInputs L env (FST mp) psi` by metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `!psi. CL_Model_WhnfClaim L env (FST mp) psi FF /\
         CL_Model_DefEqClaim L env (FST mp) psi FF /\
         CL_Model_InferClaim L env (FST mp) psi FF /\
         CL_Model_InferReads L env (FST mp) psi FF` by
    metis_tac [CL_Model_Rules_checkSoundAt, CL_Model_inferReads_of] >>
  `?A. !psi. CL_Verify_denote (FST mp) env psi 0 value = SOME (A psi)` by
    (qexists_tac `\psi. THE (CL_Verify_denote (FST mp) env psi 0 value)` >>
     gen_tac >>
     `?a. CL_Verify_denote (FST mp) env psi 0 value = SOME a` by
        metis_tac [CL_Model_acceptedReads_of] >> simp []) >>
  `?Ta. !psi. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME (Ta psi)` by
    (qexists_tac `\psi. THE (CL_Verify_denote (FST mp) env psi 0 cv.type)` >>
     gen_tac >>
     `?a. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME a` by
        metis_tac [CL_Model_acceptedReads_of] >> simp []) >>
  `!psi. ?t. CL_Verify_denote (FST mp) env psi 0 vtype = SOME t /\
        (!rho. CL_Semantics_WellDenoted L rho (A psi)) /\
        (!rho. CL_Model_WellDenotedTy L rho t) /\
        (!rho. L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho t))` by
    (gen_tac >> irule opaque_closed_rows >> metis_tac []) >>
  `!psi rho. CL_Semantics_WellDenoted L rho (Ta psi) /\
             CL_SetTheory_IsTy L (CL_Semantics_interp L rho (Ta psi))` by
    (rpt gen_tac >>
     `CL_Model_SortSemAt L env (FST mp) psi FF` by metis_tac [CL_Model_sortSemAt_of_claims] >>
     qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _` (mp_tac o
       Q.SPECL [`0`,`cv.type`,`stype`,`u`,`[]`,`Ta (psi:CL_Name -> num)`] o REWRITE_RULE [CL_Model_SortSemAt_def]) >>
     `CL_Model_CtxOk L env (FST mp) psi 0 [] cv.type` by metis_tac [CL_Model_CtxOk_nil] >>
     `CL_whnf CL_CheckMode_verified F env FF 0 stype = CL_Except_ok (CL_Expr_sort u)` by
       metis_tac [CL_ensureSortCore_inv] >>
     simp [CL_Semantics_Sat_nil] >>
     simp [] >>
     disch_then (qspec_then `rho` strip_assume_tac) >> simp [] >>
     drule_all CL_SetTheory_IsTy_of_mem_univ >> simp []) >>
  `!psi rho. L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho (Ta psi))` by
    (rpt gen_tac >>
     qpat_x_assum `!psi. ?t. _` (qspec_then `psi` strip_assume_tac) >>
     `CL_Model_DefEqClaim L env (FST mp) psi FF` by metis_tac [] >>
     `CL_Model_CtxOk L env (FST mp) psi 0 [] vtype /\
      CL_Model_CtxOk L env (FST mp) psi 0 [] cv.type` by metis_tac [CL_Model_CtxOk_nil] >>
     qpat_x_assum `CL_Model_DefEqClaim _ _ _ _ _` (mp_tac o
       Q.SPECL [`0`,`vtype`,`cv.type`,`[]`] o REWRITE_RULE [CL_Model_DefEqClaim_def]) >>
     simp [] >>
     fs [CL_Model_WellDenotedTy_def, CL_Semantics_Sat_nil] >>
     disch_then (qspec_then `rho` assume_tac) >>
     `CL_Semantics_interp L rho t = CL_Semantics_interp L rho (Ta psi)` by
       (irule CL_Model_eq_of_IsTy_of_ne_pt >> metis_tac []) >> metis_tac []) >>
  `!psi rho. CL_Semantics_WellDenoted L rho (A psi)` by
    (rpt gen_tac >> qpat_x_assum `!psi. ?t. _` (qspec_then `psi` strip_assume_tac) >> simp []) >>
  `!psi. CL_Term_Term_Closed (A psi)` by metis_tac [CL_Verify_denote_closed, CL_Verify_denoteClosed_def] >>
  `!psi k. CL_Term_Term_liftN 1 (A psi) k = A psi` by metis_tac [CL_Verify_denote_liftN_eq_self] >>
  `!p q. (!n. MEM n cv.levelParams ==> p n = q n) ==> A p = A q` by
    (rpt gen_tac >> strip_tac >>
     `CL_Verify_denote (FST mp) env p 0 value = CL_Verify_denote (FST mp) env q 0 value` by
       (irule CL_Model_denote_params_ext >> conj_tac
        >- (qexists_tac `cv.levelParams` >> simp [])
        >- (qexists_tac `L` >> simp [])) >>
     qpat_x_assum `CL_Verify_denote _ _ p 0 value = _` mp_tac >>
     qpat_x_assum `!psi. CL_Verify_denote _ _ psi 0 value = SOME (A psi)`
       (fn h => rewrite_tac [h, SOME_11]) >> simp []) >>
  qabbrev_tac `prop = CL_Model_SemPropType L (FST mp) env cv.type` >>
  qabbrev_tac `B = if prop then (\psi:CL_Name -> num. CL_Term_Term_prf) else A` >>
  `prop ==> !psi rho. CL_Semantics_interp L rho (A psi) = CL_SetTheory_pt L` by
    (qunabbrev_tac `prop` >> rw [CL_Model_SemPropType_def] >>
     metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]) >>
  `!psi rho. CL_Semantics_interp L rho (B psi) = CL_Semantics_interp L rho (A psi)` by
    (qunabbrev_tac `B` >> rw [CL_Semantics_interp_def]) >>
  `!p q. (!n. MEM n cv.levelParams ==> p n = q n) ==> B p = B q` by
    (rpt gen_tac >> strip_tac >> Cases_on `prop` >> simp [Abbr`B`]) >>
  `!psi. CL_Term_Term_Closed (B psi)` by
    (qunabbrev_tac `B` >> rw [CL_Term_Term_Closed_def,CL_Term_Term_bvarsBelow_def] >>
     fs [CL_Term_Term_Closed_def]) >>
  `!psi rho. CL_Semantics_WellDenoted L rho (B psi)` by
    (qunabbrev_tac `B` >> rw [CL_Semantics_WellDenoted_prf]) >>
  qabbrev_tac `c0 = CL_ConstantInfo_axiomInfo
                    (<|name := cv.name; levelParams := cv.levelParams; type := cv.type|> : CL_ConstantVal)` >>
  `CL_ConstantInfo_name c0 = cv.name /\
   (CL_ConstantInfo_toConstantVal c0).levelParams = cv.levelParams /\
   (CL_ConstantInfo_toConstantVal c0).type = cv.type` by
     simp [Abbr`c0`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `!C. (!psi. CL_Term_Term_Closed (C psi)) ==> CL_Model_ConsHead env c0 C` by
    (gen_tac >> strip_tac >> irule CL_Model_ConsHead_ofFresh >> simp [] >> simp [Abbr`c0`]) >>
  `CL_Model_EnvModel L <|consts := c0 :: env.consts; tables := env.tables|>
     (CL_Verify_acvalWith (FST mp) cv.name A) /\
   CL_Model_EnvModel L <|consts := c0 :: env.consts; tables := env.tables|>
     (CL_Verify_acvalWith (FST mp) cv.name B)` by
    (qpat_x_assum `CL_ConstantInfo_name c0 = cv.name`
       (fn h => assume_tac h >> ONCE_REWRITE_TAC [GSYM h]) >>
     rpt conj_tac >> irule opaque_core_model >> simp []) >>
  `!psi. CL_Verify_denote (CL_Verify_acvalWith (FST mp) cv.name B)
      <|consts := c0 :: env.consts; tables := env.tables|> psi 0 cv.type = SOME (Ta psi)` by
    (gen_tac >>
     mp_tac (Q.SPECL [`env`,`FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,`c0`,`B`] CL_Model_denote_cons_mono) >>
     simp [] >> metis_tac [CL_Verify_constsBound_of_constsResolve]) >>
  `~MEM cv.name CL_natOpNames /\ ~MEM cv.name CL_natDivModNames` by metis_tac [CL_not_mem_natOpNames_of] >>
  `(!phi. CL_Model_NatOps L env (FST mp) phi) /\
   (!phi. CL_Model_DivMod L env (FST mp) phi) /\
   CL_Model_EqLaw L env (FST mp) /\ CL_Model_ReduceOps L env (FST mp)` by
     fs [CL_Model_EnvModelM_def] >>
  opaque_model_step CL_Model_coverStepLeaf_cons [`c0`,`B`,`prop`] >>
  simp [] >>
  impl_tac >- simp [Abbr`c0`] >>
  impl_tac >- simp [Abbr`c0`] >>
  impl_tac >- simp [Abbr`B`] >>
  disch_then irule >>
  opaque_model_step CL_Model_declStep_preserves_of_cons [`c0`,`B`] >>
  simp [CL_Model_coreCons_def] >>
  impl_tac >- (simp [CL_Model_WellDenotedTy_def] >> metis_tac []) >>
  impl_tac >- simp [Abbr`c0`] >>
  impl_tac >- (opaque_model_step CL_Model_natHeads_cons_fresh [`c0`,`B`] >> simp [] >> simp [Abbr`c0`]) >>
  impl_tac >- (gen_tac >> opaque_model_step CL_Model_natOps_cons_fresh [`phi`] >> simp [] >>
     disch_then (mp_tac o Q.SPECL [`c0`,`B`]) >> simp []) >>
  impl_tac >- (gen_tac >> opaque_base_step CL_Model_divMod_cons_fresh [`phi`] >> simp [] >>
     disch_then (mp_tac o Q.SPECL [`c0`,`B`]) >> simp []) >>
  impl_tac >- (opaque_base_step CL_Model_eqLaw_cons_valueKind [] >> simp [] >>
     disch_then (mp_tac o Q.SPECL [`c0`,`B`]) >> simp [] >> simp [Abbr`c0`]) >>
  impl_tac >- (opaque_model_step CL_Model_recRules_cons_fresh [`c0`,`B`] >> simp [] >> simp [Abbr`c0`]) >>
  impl_tac >-
   (irule CL_Model_ReduceOps_of_alike >> simp [] >>
    qexists_tac `CL_Verify_acvalWith (FST mp) cv.name A` >> simp [] >>
    conj_tac >- (irule CL_Model_leavesAlike_acvalWith >> metis_tac []) >>
    opaque_model_step CL_Model_reduceOps_install [`FF`,`cv`,`value`,`cv.type`,`value`,`A`,`Ta`] >>
    fs [Abbr`c0`]) >>
  impl_tac >- (opaque_model_step CL_Model_towerOk_cons_fresh [`c0`,`B`] >> simp []) >> simp []
QED
