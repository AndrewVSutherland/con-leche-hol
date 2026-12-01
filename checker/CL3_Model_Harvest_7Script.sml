Theory CL3_Model_Harvest_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Error
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CL_Semantics_WellDenoted_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Model_Env_Laws CLT_Kernel_Level CLT_Semantics_Sat
  CLT_Verify_Denote_VClosed CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL_SetTheory_Derive_Pt_2
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_EnvGuards_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_Interp_1
  CL3_Model_Capstone_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
  CL3_Model_RecRulesCons_5 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1
  CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Rules_Recompose_1
  CL3_Semantics_DeclRun_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_CtxOkKit_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4
  CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Verify_Extend_Sibs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem harvest_core_model[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  CL_Model_ConsHead env c0 A /\
  (!psi1 psi2. (!p. MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==>
                          psi1 p = psi2 p) ==> A psi1 = A psi2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <|consts := c0 :: env.consts; tables := env.tables|>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  REWRITE_TAC [CL_Model_ConsHead_def, CL_Model_EnvModel_def] >> strip_tac >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> simp [CL_Verify_acvalWith_def] >> rw [])
  >- (mp_tac (Q.SPECL [`env`,`m`,`CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A`,`c0`]
        CL_Model_basisPinnedTT_consFresh) >>
      simp [CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self] >> metis_tac [])
  >- metis_tac [CL_Verify_ProjOkT_cons]
  >- metis_tac [CL_RecCtorsStored_cons]
  >- (mp_tac (Q.SPECL [`m`,`env`,`c0`,`A`] CL_Verify_acvalWith_params) >> simp [])
  >- metis_tac [CL_Model_acvalWith_wellDenoted]
QED

(* Lean: ConLeche.Model.harvestAxiomAt  Model_Harvest.lean:865 *)
Theorem CL_Model_harvestAxiomAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (type':CL_Expr) (A:(CL_Name -> num) -> CL_Term_Term).
          ~CL_natOpName cv.name ==>
          CL_Semantics_ConstantValRun FF env cv type' ==>
          CL_EnvWF
            <| consts := (CL_ConstantInfo_axiomInfo
                          (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                          env.consts) ;
               tables := env.tables |> ==>
          ~MEM cv.name CL_reservedBasisNames ==>
          (!(psi:CL_Name -> num). CL_Term_Term_Closed (A psi)) ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p cv.levelParams ==> psi1 p = psi2 p) ==> A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 type' = SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          ~MEM cv.name CL_reduceOpNames ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L
                <| consts := (CL_ConstantInfo_axiomInfo
                              (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                              env.consts) ;
                   tables := env.tables |>
                (FST mp') /\
              CL_Model_EnvModelM L
                <| consts := (CL_ConstantInfo_axiomInfo
                              (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                              env.consts) ;
                   tables := env.tables |>
                (FST mp')
                (SND mp')) /\
             CL_Model_CoverRel L env
               <| consts := (CL_ConstantInfo_axiomInfo
                             (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                             env.consts) ;
                  tables := env.tables |>
               (FST mp)
               (FST mp') /\
             (CL_Model_SemPropType L (FST mp) env cv.type ==>
              FST mp' cv.name = (\(x:CL_Name -> num). CL_Term_Term_prf)) /\
             (~CL_Model_SemPropType L (FST mp) env cv.type ==> FST mp' cv.name = A) /\
             (CL_Model_LfpCover L env (SND mp) [] ==>
              CL_Model_LfpCover L
                <| consts := (CL_ConstantInfo_axiomInfo
                              (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                              env.consts) ;
                   tables := env.tables |>
                (SND mp')
                []))))
Proof
  rpt strip_tac >> fs [CL_Semantics_ConstantValRun_def, IS_NONE_EQ_NONE] >>
  gvs [] >>
  qabbrev_tac `c0 = CL_ConstantInfo_axiomInfo
     (<|name := cv.name; levelParams := cv.levelParams; type := cv.type|> : CL_ConstantVal)` >>
  `CL_ConstantInfo_name c0 = cv.name /\
   (CL_ConstantInfo_toConstantVal c0).type = cv.type /\
   (CL_ConstantInfo_toConstantVal c0).levelParams = cv.levelParams` by
    simp [Abbr`c0`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE` by simp [] >>
  `CL_Expr_WScoped 0 cv.type /\ CL_Expr_fvarLeaves cv.type = []` by
    metis_tac [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded cv.type` by simp [CL_Expr_LeavesBounded_def] >>
  `CL_Verify_ConstsBound env cv.type` by metis_tac [CL_Verify_constsBound_of_constsResolve] >>
  `!psi. ?ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta` by
    (gen_tac >> irule CL_Model_acceptedReads_of >> metis_tac []) >>
  `!psi rho. CL_Model_WellDenotedTy L rho
     (THE (CL_Verify_denote (FST mp) env psi 0 cv.type))` by
    (rpt gen_tac >>
     `CL_Model_Rules_RulesInputs L env (FST mp) psi` by
       metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
     `CL_Model_WhnfClaim L env (FST mp) psi FF /\ CL_Model_InferClaim L env (FST mp) psi FF` by
       metis_tac [CL_Model_Rules_checkSoundAt] >>
     `CL_Model_InferReads L env (FST mp) psi FF` by simp [CL_Model_inferReads_of] >>
     `CL_Model_SortSemAt L env (FST mp) psi FF` by simp [CL_Model_sortSemAt_of_claims] >>
     `CL_Model_CtxOk L env (FST mp) psi 0 [] cv.type` by simp [CL_Model_CtxOk_nil] >>
     `CL_Semantics_Sat L [] rho` by simp [CL_Semantics_Sat_nil] >>
     `CL_whnf CL_CheckMode_verified F env FF 0 stype = CL_Except_ok (CL_Expr_sort u)` by
       metis_tac [CL_ensureSortCore_inv] >>
     qpat_x_assum `!psi. ?ta. _` (qspec_then `psi` strip_assume_tac) >>
     qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_Model_SortSemAt_def]) >>
     disch_then (qspecl_then [`0`,`cv.type`,`stype`,`u`,`[]`,`ta`] mp_tac) >>
     simp [CL_Model_WellDenotedTy_def] >>
     disch_then (qspec_then `rho` mp_tac) >>
     simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  qabbrev_tac `B = if CL_Model_SemPropType L (FST mp) env cv.type
                    then (\psi. CL_Term_Term_prf) else A` >>
  `(!psi. CL_Term_Term_Closed (B psi)) /\
   (!psi rho. CL_Semantics_WellDenoted L rho (B psi)) /\
   (!psi1 psi2. (!p. MEM p cv.levelParams ==> psi1 p = psi2 p) ==> B psi1 = B psi2)` by
    (Cases_on `CL_Model_SemPropType L (FST mp) env cv.type` >>
     fs [Abbr`B`, CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def,
         CL_Semantics_WellDenoted_prf]) >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
     !rho. L.Mem (CL_Semantics_interp L rho (B psi)) (CL_Semantics_interp L rho ta)` by
    (rpt strip_tac >> Cases_on `CL_Model_SemPropType L (FST mp) env cv.type`
     >- (simp [Abbr`B`] >>
         `L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta)` by
           metis_tac [] >>
         `L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univZero L)` by
           metis_tac [CL_Model_SemPropType_def] >>
         `CL_Semantics_interp L rho (A psi) = CL_SetTheory_pt L` by
           metis_tac [CL_SetTheory_eq_pt_of_mem_univZero] >>
         metis_tac [CL_Semantics_interp_prf])
     >- (simp [Abbr`B`] >> metis_tac [])) >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
      CL_Verify_denote (CL_Verify_acvalWith (FST mp) cv.name B)
         <|consts := c0 :: env.consts; tables := env.tables|> psi 0 cv.type = SOME ta` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`env`,`FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,`c0`,`B`] CL_Model_denote_cons_mono) >> simp [] >>
     disch_then (qspecl_then [`cv.type`,`psi`,`0`] mp_tac) >> simp [] >>
     disch_then (qspec_then `ta` mp_tac) >> simp []) >>
  `CL_Model_ConsHead env c0 B` by
    (irule CL_Model_ConsHead_ofFresh >> simp [Abbr`c0`, CL_ConstantInfo_name_def,
      CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_distinct]) >>
  `CL_Model_EnvModel L <|consts := c0 :: env.consts; tables := env.tables|>
    (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) B)` by
    (irule harvest_core_model >> simp []) >>
  `(!cv caps. c0 <> CL_ConstantInfo_indInfo cv caps) /\
   (!cv a b n. c0 <> CL_ConstantInfo_ctorInfo cv a b n) /\
   (!cv a b k rules. c0 <> CL_ConstantInfo_recInfo cv a b k rules)` by
    simp [Abbr`c0`, CL_ConstantInfo_distinct] >>
  `~MEM (CL_ConstantInfo_name c0) CL_natOpNames /\
   ~MEM (CL_ConstantInfo_name c0) CL_natDivModNames` by metis_tac [CL_not_mem_natOpNames_of] >>
  `(!phi. CL_Model_NatOps L env (FST mp) phi) /\
   (!phi. CL_Model_DivMod L env (FST mp) phi) /\
   CL_Model_EqLaw L env (FST mp) /\ CL_Model_ReduceOps L env (FST mp)` by
    (qpat_x_assum `CL_Model_EnvModelM L env _ _`
       (mp_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >> simp []) >>
  `?mp'. (CL_Model_EnvModel L <|consts := c0 :: env.consts; tables := env.tables|> (FST mp') /\
           CL_Model_EnvModelM L <|consts := c0 :: env.consts; tables := env.tables|> (FST mp') (SND mp')) /\
          FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) B` by
    (qpat_assum `CL_SetTheory L`
       (qspecl_then [`env`,`mp`] mp_tac o MATCH_MP CL_Model_declStep_preserves_of_cons) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`c0`,`B`] mp_tac) >>
     simp [CL_Model_coreCons_def] >>
     disch_then irule >> rpt conj_tac
     >- simp [Abbr`c0`, CL_ConstantInfo_distinct]
     >- (rpt strip_tac >> metis_tac [THE_DEF, SOME_11])
     >- (rpt strip_tac >> metis_tac [SOME_11])
     >- metis_tac []
     >- metis_tac [CL_Model_divMod_cons_fresh]
     >- metis_tac [CL_Model_natHeads_cons_fresh]
     >- metis_tac [CL_Model_natOps_cons_fresh]
     >- (qpat_assum `CL_SetTheory L`
           (qspecl_then [`env`,`mp`] mp_tac o MATCH_MP CL_Model_recRules_cons_fresh) >>
         impl_tac >- simp [] >> disch_then (qspecl_then [`c0`,`B`] mp_tac) >> simp [])
     >- (qpat_assum `CL_SetTheory L`
           (qspecl_then [`env`,`mp`] mp_tac o MATCH_MP CL_Model_towerOk_cons_fresh) >>
         impl_tac >- simp [] >> disch_then (qspecl_then [`c0`,`B`] mp_tac) >> simp [])
     >- (qpat_assum `CL_SetTheory L`
           (qspecl_then [`env`,
             `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`]
             mp_tac o MATCH_MP CL_Model_eqLaw_cons_valueKind) >>
         simp [] >> disch_then (qspecl_then [`c0`,`B`] mp_tac) >> simp [])
     >- (qpat_assum `CL_SetTheory L`
           (qspecl_then [`env`,
             `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`]
             mp_tac o MATCH_MP CL_Model_reduceOps_cons_fresh) >>
         simp [] >> disch_then (qspecl_then [`c0`,`B`] mp_tac) >> simp [])) >>
  qpat_assum `CL_SetTheory L`
    (qspecl_then [`env`,`mp`] mp_tac o MATCH_MP CL_Model_coverA_cons) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`c0`,`B`,`[]`,`[]`] mp_tac) >>
  simp [Abbr`c0`, CL_ConstantInfo_distinct, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def] >>
  impl_tac >- (qexists_tac `mp'` >>
               simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  disch_then (qx_choose_then `mm` strip_assume_tac) >>
  qexists_tac `mm` >>
  simp [CL_Verify_acvalWith_self, Abbr`B`]
QED
