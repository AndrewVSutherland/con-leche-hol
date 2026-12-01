Theory CL3_Model_Harvest_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Error CL_Verify_Shift_1
  CL_Verify_Leaves_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CL_Semantics_WellDenoted_1 CLT_Term_Syntax
  CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL_Semantics_Sat_1 CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Model_Env_Laws CLT_Term_Subst CLT_Kernel_Level
  CLT3_Kernel_Checker CLT_Semantics_Sat CLT_Verify_Denote_VClosed CLT3_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1 CL_Verify_Denote_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Shift_3
  CLT_Verify_EnvWF CLT_Model_Currency CL_Kernel_Name_1 CLT_Verify_Level CL_SetTheory_Derive_Pt_2
  CLT_Verify_Shift CLT_SetModel_Ops CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Verify_EnvGuards_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Kernel_Checker_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Env_LeafInterp_1 CL3_Model_Env_LeafInterp_2 CL3_Model_Env_LeafInterp_3 CL3_Semantics_Interp_1
  CL3_Model_Capstone_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_RecRulesCons_1
  CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Model_DivMod_1
  CL3_Model_DivMod_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Kernel_CoreDefs_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Extend_Sibs_1 CL3_Semantics_Decl_1 CL3_Model_Rules_Recompose_1
  CL3_Semantics_DeclRun_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Reading_Levels_1 CL3_Model_CtxOkKit_1 CL3_Kernel_CheckerBase_1
  CL3_Model_DivModCert_1 CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4
  CL3_Model_DivModCert_5 CL3_Model_DivModCert_6 CL3_Model_DivModCert_7 CL3_Model_DivModCert_8
  CL3_Model_DivModCert_9 CL3_Model_DivModCert_10 CL3_Model_DivModCert_11 CL3_Model_DivModCert_12
  CL3_Model_DivModCert_13 CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem harvest_scope:
  !e. ~CL_Expr_hasFvar e ==>
  CL_Expr_WScoped 0 e /\ CL_Expr_fvarLeaves e = [] /\ CL_Expr_LeavesBounded e
Proof
  metis_tac [CL_Expr_WScoped_of_not_hasFvar,
    CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar, CL_Expr_LeavesBounded_def, MEM]
QED

Theorem harvest_inferred_scope:
  !env FF e t.
    CL_EnvWF env /\ CL_Expr_WScoped 0 e /\ CL_Expr_fvarLeaves e = [] /\
    CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_LeavesBounded e /\
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 e = CL_Except_ok t ==>
    CL_Expr_WScoped 0 t /\ CL_Expr_fvarLeaves t = [] /\
    CL_Expr_looseBVarsBounded 0 t /\ CL_Expr_LeavesBounded t
Proof
  rpt strip_tac
  >- metis_tac [CL_inferTypeCore_WScoped]
  >- (Cases_on `CL_Expr_fvarLeaves t` >> fs [] >>
      metis_tac [CL_inferTypeCore_fvarLeaves, MEM])
  >- metis_tac [CL_inferTypeCore_looseBVars]
  >> rw [CL_Expr_LeavesBounded_def]
  >> metis_tac [CL_inferTypeCore_fvarLeaves, MEM]
QED

Theorem harvest_read:
  !L env m phi FF e t.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Expr_WScoped 0 e /\ CL_Expr_fvarLeaves e = [] /\
    CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_LeavesBounded e /\
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 e = CL_Except_ok t /\
    CL_Model_InferReads L env m phi FF /\ CL_Model_InferClaim L env m phi FF ==>
    ?ea ta. CL_Verify_denote m env phi 0 e = SOME ea /\
       CL_Verify_denote m env phi 0 t = SOME ta /\
       (!rho. CL_Semantics_WellDenoted L rho ea) /\
       (!rho. CL_Model_WellDenotedTy L rho ta) /\
       (!rho. L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))
Proof
  rpt strip_tac
  >> `CL_Model_CtxOk L env m phi 0 [] e` by metis_tac [CL_Model_CtxOk_nil]
  >> `?ea. CL_Verify_denote m env phi 0 e = SOME ea`
       by metis_tac [CL_Model_acceptedReads_of]
  >> `?ta. CL_Verify_denote m env phi 0 t = SOME ta`
       by metis_tac [CL_Model_InferReads_def]
  >> qexistsl_tac [`ea`, `ta`]
  >> metis_tac [CL_Model_InferClaim_def, CL_Semantics_Sat_nil]
QED

Theorem harvest_read_default:
  !L env m FF e t.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Expr_WScoped 0 e /\ CL_Expr_fvarLeaves e = [] /\
    CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_LeavesBounded e /\
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 e = CL_Except_ok t /\
    (!phi. CL_Model_InferReads L env m phi FF) /\ (!phi. CL_Model_InferClaim L env m phi FF) ==>
    ?A. (!phi. CL_Verify_denote m env phi 0 e = SOME (A phi)) /\
        (!phi. ?ta. CL_Verify_denote m env phi 0 t = SOME ta /\
          (!rho. CL_Semantics_WellDenoted L rho (A phi)) /\
          (!rho. CL_Model_WellDenotedTy L rho ta) /\
          (!rho. L.Mem (CL_Semantics_interp L rho (A phi)) (CL_Semantics_interp L rho ta)))
Proof
  rpt strip_tac
  >> qexists_tac `\phi. THE (CL_Verify_denote m env phi 0 e)`
  >> simp [] >> conj_tac >> gen_tac
  >> `?ea ta. CL_Verify_denote m env phi 0 e = SOME ea /\
       CL_Verify_denote m env phi 0 t = SOME ta /\
       (!rho. CL_Semantics_WellDenoted L rho ea) /\
       (!rho. CL_Model_WellDenotedTy L rho ta) /\
       (!rho. L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))`
       by metis_tac [harvest_read]
  >> simp [] >> metis_tac []
QED

Theorem harvest_transfer_mem:
  !L env m phi FF vt ty va ta.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Model_DefEqClaim L env m phi FF /\
    CL_isDefEqCore CL_CheckMode_verified F env FF 0 vt ty = CL_Except_ok T /\
    CL_Expr_WScoped 0 vt /\ CL_Expr_fvarLeaves vt = [] /\
    CL_Expr_looseBVarsBounded 0 vt /\ CL_Expr_LeavesBounded vt /\
    CL_Expr_WScoped 0 ty /\ CL_Expr_fvarLeaves ty = [] /\
    CL_Expr_looseBVarsBounded 0 ty /\ CL_Expr_LeavesBounded ty /\
    CL_Verify_denote m env phi 0 vt = SOME va /\
    CL_Verify_denote m env phi 0 ty = SOME ta /\
    (!rho. CL_Model_WellDenotedTy L rho va) /\
    (!rho. CL_Model_WellDenotedTy L rho ta) ==>
    !rho. CL_Semantics_interp L rho va = CL_Semantics_interp L rho ta
Proof
  rpt strip_tac
  >> `CL_Model_CtxOk L env m phi 0 [] vt /\ CL_Model_CtxOk L env m phi 0 [] ty`
     by metis_tac [CL_Model_CtxOk_nil]
  >> fs [CL_Model_WellDenotedTy_def]
  >> irule CL_Model_eq_of_IsTy_of_ne_pt >> rpt conj_tac
  >> TRY (first_assum ACCEPT_TAC) >> TRY (first_x_assum irule)
  >> metis_tac [CL_Model_DefEqClaim_def, CL_Semantics_Sat_nil]
QED

Theorem harvest_core:
  !L env m c A.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Env_findQ env (CL_ConstantInfo_name c) = NONE /\
    CL_Model_ConsHead env c A /\
    (!p q. (!n. MEM n (CL_ConstantInfo_toConstantVal c).levelParams ==> p n = q n) ==> A p = A q) /\
    (!p rho. CL_Semantics_WellDenoted L rho (A p)) ==>
    CL_Model_EnvModel L <|consts := c :: env.consts; tables := env.tables|>
      (CL_Model_coreCons L env m c A)
Proof
  simp [CL_Model_coreCons_def, CL_Model_EnvModel_def, CL_Model_ConsHead_def]
  >> rpt strip_tac
  >- (Cases_on `n = CL_ConstantInfo_name c` >>
      gs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne])
  >- (mp_tac (Q.SPECL [`env`, `m`, `CL_Verify_acvalWith m (CL_ConstantInfo_name c) A`, `c`]
           CL_Model_basisPinnedTT_consFresh) >>
      simp [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne])
  >- (mp_tac (Q.SPECL [`env`, `c`] CL_Verify_ProjOkT_cons) >> simp [])
  >- (mp_tac (Q.SPECL [`env`, `c`] CL_RecCtorsStored_cons) >> simp [])
  >- (mp_tac (Q.SPECL [`m`, `env`, `c`, `A`] CL_Verify_acvalWith_params) >>
      simp [] >> disch_then (qspecl_then [`n`, `ci`, `psi1`, `psi2`] mp_tac) >> simp [])
  >> Cases_on `n = CL_ConstantInfo_name c`
  >> gs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne]
QED

fun harvest_mp qs th =
  let
    fun go prems [] t = mp_tac (List.foldl (fn (p,u) => DISCH p u) t prems)
      | go prems (remaining as q::rest) t =
          if boolSyntax.is_imp (concl t) then
            let val (p,_) = boolSyntax.dest_imp (concl t)
            in go (p::prems) remaining (UNDISCH t) end
          else Q.SPEC_THEN q (go prems rest) t
  in go [] qs th end;

(* Lean: ConLeche.Model.harvestDefn  Model_Harvest.lean:178 *)
Theorem CL_Model_harvestDefn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint) (env2:CL_Env).
          CL_Semantics_DeclDefnRun FF env cv value hint env2 ==>
          CL_EnvWF env2 ==>
          ~MEM cv.name CL_reservedBasisNames ==>
          CL_Model_CoverStepLeaf L env mp env2 cv.name (CL_Model_SemPropType L (FST mp) env cv.type)))
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_Semantics_DeclDefnRun _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Semantics_DeclDefnRun_def])
  >> qpat_x_assum `CL_Semantics_ConstantValRun _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Semantics_ConstantValRun_def, optionTheory.IS_NONE_EQ_NONE])
  >> qpat_x_assum `CL_Semantics_ValueFrontRun _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Semantics_ValueFrontRun_def])
  >> gvs []
  >> `CL_Expr_WScoped 0 value /\ CL_Expr_fvarLeaves value = [] /\ CL_Expr_LeavesBounded value`
       by metis_tac [harvest_scope]
  >> `CL_Expr_WScoped 0 cv.type /\ CL_Expr_fvarLeaves cv.type = [] /\ CL_Expr_LeavesBounded cv.type`
       by metis_tac [harvest_scope]
  >> `CL_EnvWF env /\ (!n psi. CL_Term_Term_Closed (FST mp n psi))`
       by fs [CL_Model_EnvModel_def]
  >> `CL_Expr_WScoped 0 vtype /\ CL_Expr_fvarLeaves vtype = [] /\
      CL_Expr_looseBVarsBounded 0 vtype /\ CL_Expr_LeavesBounded vtype`
       by metis_tac [harvest_inferred_scope]
  >> `!phi. CL_Model_Rules_RulesInputs L env (FST mp) phi`
       by metis_tac [CL_Model_Rules_RulesInputs_ofSem]
  >> `!phi. CL_Model_WhnfClaim L env (FST mp) phi FF /\
             CL_Model_DefEqClaim L env (FST mp) phi FF /\
             CL_Model_InferClaim L env (FST mp) phi FF /\
             CL_Model_InferReads L env (FST mp) phi FF`
       by metis_tac [CL_Model_Rules_checkSoundAt, CL_Model_inferReads_of]
  >> `?A. (!phi. CL_Verify_denote (FST mp) env phi 0 value = SOME (A phi)) /\
        (!phi. ?ta. CL_Verify_denote (FST mp) env phi 0 vtype = SOME ta /\
          (!rho. CL_Semantics_WellDenoted L rho (A phi)) /\
          (!rho. CL_Model_WellDenotedTy L rho ta) /\
          (!rho. L.Mem (CL_Semantics_interp L rho (A phi)) (CL_Semantics_interp L rho ta)))`
       by metis_tac [harvest_read_default]
  >> `?Ta. (!phi. CL_Verify_denote (FST mp) env phi 0 cv.type = SOME (Ta phi)) /\
          (!phi rho. CL_Model_WellDenotedTy L rho (Ta phi))`
       by (sg `?Ta. (!phi. CL_Verify_denote (FST mp) env phi 0 cv.type = SOME (Ta phi)) /\
                   (!phi rho. CL_Semantics_WellDenoted L rho (Ta phi))`
           >- metis_tac [harvest_read_default] >>
           qexists_tac `Ta` >> simp [CL_Model_WellDenotedTy_def] >> rpt strip_tac >>
           `CL_Model_SortSemAt L env (FST mp) phi FF`
             by metis_tac [CL_Model_sortSemAt_of_claims] >>
           `CL_whnf CL_CheckMode_verified F env FF 0 stype = CL_Except_ok (CL_Expr_sort u)`
             by metis_tac [CL_ensureSortCore_inv] >>
           qpat_x_assum `CL_Model_SortSemAt L env _ phi FF`
             (qspecl_then [`0`, `cv.type`, `stype`, `u`, `[]`, `Ta phi`] mp_tac o
              REWRITE_RULE [CL_Model_SortSemAt_def]) >>
           simp [CL_Model_CtxOk_nil, CL_Semantics_Sat_nil] >> simp [] >>
           disch_then (qspec_then `rho` strip_assume_tac) >>
           irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >>
           qexists_tac `CL_Level_eval phi u` >> simp [])
  >> `!phi rho. L.Mem (CL_Semantics_interp L rho (A phi)) (CL_Semantics_interp L rho (Ta phi))`
       by (rpt gen_tac >> qpat_x_assum `!phi. ?ta. CL_Verify_denote _ _ _ _ vtype = _ /\ _` (qspec_then `phi` strip_assume_tac) >>
           `CL_Semantics_interp L rho ta = CL_Semantics_interp L rho (Ta phi)`
             by metis_tac [harvest_transfer_mem] >> metis_tac [])
  >> `!phi rho. CL_Semantics_WellDenoted L rho (A phi)` by metis_tac []
  >> `!phi rho. CL_Semantics_WellDenoted L rho (Ta phi)` by fs [CL_Model_WellDenotedTy_def]
  >> `!psi. CL_Term_Term_Closed (A psi)`
       by metis_tac [CL_Verify_denote_closed, CL_Verify_Denote_1Theory.CL_Verify_denoteClosed_def]
  >> `!psi k. CL_Term_Term_liftN 1 (A psi) k = A psi`
       by metis_tac [CL_Verify_denote_liftN_eq_self]
  >> `!p q. (!n. MEM n cv.levelParams ==> p n = q n) ==> A p = A q`
       by metis_tac [CL_Model_denote_params_ext, optionTheory.SOME_11]
  >> qabbrev_tac `c = CL_ConstantInfo_defnInfo
       (<|name := cv.name; levelParams := cv.levelParams; type := cv.type|> : CL_ConstantVal) value hint`
  >> qabbrev_tac `e2 = <|consts := c :: env.consts; tables := env.tables|>`
  >> `CL_ConstantInfo_name c = cv.name /\ (CL_ConstantInfo_toConstantVal c).type = cv.type /\
      (CL_ConstantInfo_toConstantVal c).levelParams = cv.levelParams /\
      (!ci cp. c <> CL_ConstantInfo_indInfo ci cp) /\
      (!ci n1 n2 nm. c <> CL_ConstantInfo_ctorInfo ci n1 n2 nm) /\
      (!ci n1 n2 b rs. c <> CL_ConstantInfo_recInfo ci n1 n2 b rs) /\
      (!ci. c <> CL_ConstantInfo_axiomInfo ci)`
     by (unabbrev_all_tac >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def])
  >> qabbrev_tac `P = CL_Model_SemPropType L (FST mp) env cv.type`
  >> qabbrev_tac `B = if P then (\psi. CL_Term_Term_prf) else A`
  >> `(P ==> B = (\psi. CL_Term_Term_prf)) /\ (~P ==> B = A)` by (qunabbrev_tac `B` >> simp [])
  >> `P ==> !phi rho. CL_Semantics_interp L rho (A phi) = CL_SetTheory_pt L`
     by (qunabbrev_tac `P` >> metis_tac [CL_Model_SemPropType_def, CL_SetTheory_eq_pt_of_mem_univZero])
  >> `(!psi. CL_Term_Term_Closed (B psi)) /\
      (!p q. (!n. MEM n cv.levelParams ==> p n = q n) ==> B p = B q) /\
      (!phi rho. CL_Semantics_WellDenoted L rho (B phi)) /\
      (!phi rho. CL_Semantics_interp L rho (A phi) = CL_Semantics_interp L rho (B phi)) /\
      (!phi. CL_Model_LeafReads L (B phi) (A phi))`
     by (qunabbrev_tac `B` >> Cases_on `P` >>
         fs [CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def,
               CL_Semantics_WellDenoted_prf, CL_Semantics_interp_prf, CL_Model_LeafReads_def])
  >> `CL_Model_ConsHead env c A /\ CL_Model_ConsHead env c B`
     by (qunabbrev_tac `e2` >> simp [CL_Model_ConsHead_def])
  >> qabbrev_tac `mA = CL_Model_coreCons L env (FST mp) c A`
  >> qabbrev_tac `mB = CL_Model_coreCons L env (FST mp) c B`
  >> `mA = CL_Verify_acvalWith (FST mp) cv.name A /\
      mB = CL_Verify_acvalWith (FST mp) cv.name B`
     by (qunabbrev_tac `mA` >> qunabbrev_tac `mB` >> simp [CL_Model_coreCons_def])
  >> `CL_Model_EnvModel L e2 mA /\ CL_Model_EnvModel L e2 mB`
     by (qunabbrev_tac `e2` >> qunabbrev_tac `mA` >> qunabbrev_tac `mB` >>
         conj_tac >> irule harvest_core >> simp [])
  >> `CL_Model_LeavesAlike L mA mB`
     by (harvest_mp [`L`, `FST mp`, `cv.name`, `A`, `B`] CL_Model_leavesAlike_acvalWith >> simp [])
  >> `!phi. CL_Verify_denote mB e2 phi 0 cv.type = SOME (Ta phi) /\
            CL_Verify_denote mB e2 phi 0 value = SOME (A phi)`
     by (gen_tac >> qunabbrev_tac `e2` >> conj_tac
         >- (harvest_mp [`env`, `FST mp`, `c`, `B`, `cv.type`, `phi`, `0`, `Ta phi`]
                   CL_Model_denote_cons_mono >> simp [CL_Verify_constsBound_of_constsResolve])
         >> harvest_mp [`env`, `FST mp`, `c`, `B`, `value`, `phi`, `0`, `A phi`]
                   CL_Model_denote_cons_mono >> simp [CL_Verify_constsBound_of_constsResolve])
  >> `(!phi. CL_Model_NatOps L env (FST mp) phi) /\
      (!phi. CL_Model_DivMod L env (FST mp) phi) /\
      CL_Model_EqLaw L env (FST mp) /\ CL_Model_ReduceOps L env (FST mp)`
     by fs [CL_Model_EnvModelM_def]
  >> `!phi. CL_Model_NatOps L e2 mB phi`
     by (gen_tac >> Cases_on `MEM cv.name CL_natOpNames`
         >- (`CL_natOpGuard e2 cv.name /\ CL_natOpStoredOk e2 cv.name /\
              CL_Semantics_NatEqsRun FF env
                (MAP (\eq. (CL_Expr_substConst0 cv.name value (FST eq),
                            CL_Expr_substConst0 cv.name value (SND eq)))
                     (CL_natOpEquations 0 cv.name))` by metis_tac [] >>
             `CL_Env_findQ e2 cv.name = SOME c`
               by (qunabbrev_tac `e2` >> metis_tac [CL_Env_findQ_cons_self]) >>
             `cv.levelParams = [] /\ CL_natOpTyPinned e2 cv.name cv.type`
               by (qpat_x_assum `CL_natOpStoredOk e2 _`
                   (mp_tac o REWRITE_RULE [CL_natOpStoredOk_def]) >>
                   qunabbrev_tac `c` >> simp [NULL_EQ]) >>
             `CL_natLitSupported env`
               by (qunabbrev_tac `e2` >> metis_tac [CL_Model_natLitSupported_cons_back, CL_natOpGuard_inv]) >>
             `!psi. CL_Verify_denote (FST mp) env psi 2 value = SOME (A psi)`
               by metis_tac [CL_Verify_denote_depth_of_closed, CL_Model_EnvModel_acval_closed] >>
             `CL_Model_NatOps L e2 mA phi`
               by (qunabbrev_tac `e2` >> qunabbrev_tac `c` >>
                   `((cv.name <> CL_natPredName ==>
                         CL_Model_NatBinHead L env (FST mp) phi value
                           (\rho. CL_Semantics_interp L rho (FST mp (CL_Model_natOpCodN cv.name) phi))) /\
                      (cv.name = CL_natPredName ==>
                         CL_Model_NatUnHead L env (FST mp) phi value
                           (\rho. CL_Semantics_interp L rho (FST mp CL_natName phi))) /\
                      (cv.name = CL_natBeqName \/ cv.name = CL_natBleName ==>
                        ?ciB. CL_Env_findQ env CL_boolName = SOME ciB /\
                              (CL_ConstantInfo_toConstantVal ciB).levelParams = []))`
                     by (harvest_mp [`L`, `env`, `mp`, `phi`, `cv.name`, `cv.levelParams`,
                       `cv.type`, `value`, `hint`, `Ta`, `A`] CL_Model_natSelfHead_install >> simp [] >>
                         disch_then (mp_tac o List.last o CONJUNCTS) >> simp []) >>
                   harvest_mp [`L`, `env`, `mp`, `phi`, `FF`, `cv.name`, `cv.levelParams`,
                       `cv.type`, `value`, `hint`, `A`, `mA`] CL_Model_natOps_install >> simp [] >>
                   disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))) >>
             harvest_mp [`L`, `e2`, `mA`, `mB`, `phi`] CL_Model_NatOps_of_alike >> simp [])
         >> qunabbrev_tac `e2` >>
         harvest_mp [`L`, `env`, `mp`, `phi`, `c`, `B`, `mB`] CL_Model_natOps_cons_fresh >> simp [])
  >> `!phi. CL_Model_DivMod L e2 mB phi`
     by (gen_tac >> Cases_on `MEM cv.name CL_natDivModNames`
         >- (`CL_Semantics_DivModPinRun FF env e2 cv.name value` by metis_tac [] >>
             qpat_x_assum `CL_Semantics_DivModPinRun _ _ _ _ _`
                (strip_assume_tac o REWRITE_RULE [CL_Semantics_DivModPinRun_def]) >>
             `!d e t. CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
                CL_Expr_WScoped d e ==> CL_Expr_looseBVarsBounded 0 e ==>
                CL_Expr_LeavesBounded e ==> ?ea. CL_Verify_denote (FST mp) env phi d e = SOME ea`
                by metis_tac [CL_Model_acceptedReads_of] >>
             `CL_Model_DivMod L e2 mA phi`
                by (qunabbrev_tac `e2` >> qunabbrev_tac `c` >>
                    harvest_mp [`L`, `env`, `FF`, `mp`, `phi`, `cv.name`, `cv.levelParams`,
                        `cv.type`, `value`, `hint`, `ps`, `A`, `Ta`, `mA`] CL_Model_divMod_install >> simp []) >>
             harvest_mp [`L`, `e2`, `mA`, `mB`, `phi`] CL_Model_DivMod_of_alike >> simp [])
         >> qunabbrev_tac `e2` >>
         harvest_mp [`L`, `env`, `FST mp`, `phi`, `c`, `B`, `mB`] CL_Model_divMod_cons_fresh >> simp [])
  >> `?(mp2:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L e2 (FST mp2) /\ CL_Model_EnvModelM L e2 (FST mp2) (SND mp2)) /\ FST mp2 = mB`
     by (qunabbrev_tac `e2` >>
         harvest_mp [`L`, `env`, `mp`, `c`, `B`] CL_Model_declStep_preserves_of_cons >>
         `CL_Model_coreCons L env (FST mp) c B = mB`
           by (qunabbrev_tac `mB` >> simp []) >>
         qpat_x_assum `mB = CL_Verify_acvalWith _ _ _` (fn eq =>
           qpat_x_assum `!phi. CL_Model_NatOps L _ mB phi`
             (assume_tac o REWRITE_RULE [eq]) >>
           qpat_x_assum `!phi. CL_Model_DivMod L _ mB phi`
             (assume_tac o REWRITE_RULE [eq]) >> assume_tac eq) >>
         simp [] >> REWRITE_TAC [AND_IMP_INTRO] >>
         impl_tac >-
           (rpt conj_tac
            >- metis_tac []
            >- metis_tac [optionTheory.SOME_11]
            >- (rpt strip_tac >>
                `ta = Ta psi` by metis_tac [optionTheory.SOME_11] >>
                metis_tac [])
            >- (rpt gen_tac >> disch_then strip_assume_tac >>
                qpat_x_assum `CL_ConstantInfo_defnInfo _ _ _ = c` mp_tac >>
                qunabbrev_tac `c` >> simp [] >> strip_tac >>
                qexists_tac `A psi` >>
                qpat_x_assum `!phi. CL_Verify_denote mB _ phi 0 cv.type = _ /\ _`
                  (qspec_then `psi` mp_tac) >> simp [])
            >- (harvest_mp [`L`, `env`, `mp`, `c`, `B`, `mB`] CL_Model_natHeads_cons_fresh >> simp [])
            >- (harvest_mp [`L`, `env`, `FST mp`, `c`, `B`, `mB`] CL_Model_eqLaw_cons_valueKind >> simp [])
            >- (harvest_mp [`L`, `env`, `mp`, `c`, `B`, `mB`] CL_Model_recRules_cons_fresh >> simp [])
            >- (harvest_mp [`L`, `env`, `FST mp`, `c`, `B`, `mB`] CL_Model_reduceOps_cons_fresh >> simp [])
            >> harvest_mp [`L`, `env`, `mp`, `c`, `B`, `mB`] CL_Model_towerOk_cons_fresh >> simp []) >>
         disch_then ACCEPT_TAC)
  >> qunabbrev_tac `e2`
  >> harvest_mp [`L`, `env`, `mp`, `c`, `B`, `P`] CL_Model_coverStepLeaf_cons
  >> simp []
  >> impl_tac >- (qexists_tac `mp2` >> simp [])
  >> disch_then ACCEPT_TAC
QED
