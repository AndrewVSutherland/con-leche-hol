Theory CL3_Model_IsModelBridge_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_IotaRead CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT3_Kernel_Inductives_IotaEq
  CLT3_IsModel CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT3_Kernel_ExprOps
  CLT_Verify_Denote_VClosed CLT_SetTheory_Core CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Verify_Denote CLT_Model_Currency CLT_Model_Env_Laws CLT_SetTheory_Derive_TypeU CL3_Verify_Close_1 CL3_Model_IotaReadSem_1
  CL3_Model_IotaReadSem_2 CL3_Verify_InstLevels_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2
  CL3_Model_RuleEqsSound_1 CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4
  CL3_Model_RuleEqsSound_5 CL3_Model_RuleEqsSound_6 CL3_Denotes_1 CL3_Verify_Inductives_IotaRead_1
  CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3 CL3_Verify_Resolves_1 CL3_Verify_Resolves_2
  CL3_Verify_Resolves_3 CL3_Model_OfEnvModelM_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_Inductives_IotaRead_1 CL3_Model_IndTele_1
  CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2 CL3_Model_IsModelBridge_3 CL3_Model_IsModelBridge_4
  CL3_Model_IsModelBridge_5 CL3_Model_IsModelBridge_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun bridge_st th tt = first_assum (fn st => tt (MATCH_MP th st));

Theorem bridge_fits_prefix[local]:
  CL_SetTheory L /\ LENGTH xs = LENGTH pre ==>
  (CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE B (pre ++ ds)) (xs ++ fs) rho' B <=>
   (!b. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b pre) xs (CL_Model_consN xs rho) b) /\
   CL_Model_Fits L cval env phi (CL_Model_consN xs rho) (FOLDR CL_Expr_forallE B ds) fs rho' B)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (bridge_st CL_Model_Fits_split (qspecl_then
        [`cval`,`env`,`phi`,`rho`,`rho'`,`FOLDR CL_Expr_forallE B (pre ++ ds)`,`B`,`xs`,`fs`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `rho1` (qx_choose_then `R1` strip_assume_tac)) >>
      bridge_st CL_Model_Fits_foldr_prefix (qspecl_then
        [`cval`,`env`,`phi`,`rho`,`rho1`,`FOLDR CL_Expr_forallE B (pre ++ ds)`,`R1`,`xs`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`pre ++ ds`,`B`] mp_tac) >>
      simp [DROP_APPEND2, TAKE_LENGTH_APPEND] >> metis_tac[])
  >- (simp [FOLDR_APPEND] >> irule CL_Model_Fits_append >> metis_tac[])
QED

Theorem bridge_plain_params[local]:
  CL_SetTheory L /\ LENGTH xs = rP /\ cnP <= rP /\ rl.fire = CL_RecRuleFire_plain ==>
  (!j. j < LENGTH (REVERSE (CL_RecRule_iotaParams rl rP cnP)) ==>
    CL_Denotes L cval env phi (CL_Model_consN xs rho)
      (EL j (REVERSE (CL_RecRule_iotaParams rl rP cnP))) (EL j (REVERSE (TAKE cnP xs))))
Proof
  strip_tac >>
  `MIN cnP rP = cnP` by simp[MIN_DEF] >>
  simp [CL_RecRule_iotaParams_def, LENGTH_COUNT_LIST] >> rpt strip_tac >>
  `cnP <= LENGTH xs` by decide_tac >>
  `j < LENGTH (TAKE cnP xs)` by simp [LENGTH_TAKE] >>
  `PRE (cnP - j) < cnP` by decide_tac >>
  `rP - (PRE (cnP - j) + 1) < LENGTH xs` by decide_tac >>
  simp [EL_REVERSE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, LENGTH_TAKE, EL_TAKE] >>
  `CL_Model_consN xs rho (rP - (PRE (cnP - j) + 1)) = EL (PRE (cnP - j)) xs` by
    (simp [CL_Model_consN_lt] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  pop_assum (SUBST1_TAC o SYM) >> MATCH_ACCEPT_TAC CL_Denotes_bvar
QED

Theorem bridge_closed[local]:
  CL_Model_EnvModel L env a ==> !n psi. CL_Term_Term_Closed (a n psi)
Proof
  simp [CL_Model_EnvModel_def]
QED

Theorem bridge_decl_wf[local]:
  CL_Model_EnvModel L env a /\ CL_Env_findQ env n = SOME ci ==>
  CL_ConstWF env ci
Proof
  strip_tac >> drule CL_Env_findQ_mem >> fs [CL_Model_EnvModel_def, CL_EnvWF_def]
QED

Theorem bridge_decl_read[local]:
  CL_Model_EnvModelM L env a lf /\ CL_Env_findQ env n = SOME ci ==>
  !phi. ?t. CL_Verify_denote a env phi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME t /\
      !rho. CL_Semantics_WellDenoted L rho t /\
        L.Mem (CL_Semantics_interp L rho (a n phi)) (CL_Semantics_interp L rho t)
Proof
  strip_tac >> drule_then assume_tac CL_Env_findQ_mem >>
  drule_then (SUBST1_TAC o SYM) CL_findQ_name >>
  fs [CL_Model_EnvModelM_def, CL_Model_WellDenotedTy_def] >>
  gen_tac >>
  qpat_x_assum `!c. MEM c env.consts ==> !psi. ?ta. _` (qspec_then `ci` mp_tac) >> simp[] >>
  disch_then (qspec_then `phi` mp_tac) >>
  strip_tac >> qexists_tac `ta` >> simp[] >> metis_tac[]
QED

Theorem bridge_denote_closed[local]:
  CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (a n psi)) /\
  CL_Verify_denote a env phi 0 e = SOME t /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e ==>
  CL_Denotes L (CL_Model_cvalOf L a) env phi rho e (CL_Semantics_interp L rho t)
Proof
  strip_tac >>
  bridge_st CL_Model_Denotes_of_denote (qspec_then `a` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`phi`,`0`,`e`,`t`] mp_tac) >>
  simp [CL_Expr_closeN_of_hasFvar, CL_Model_fvarsBelow_zero_of_not_hasFvar]
QED

Theorem bridge_decl_mem[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a lf ==>
  !n ci. CL_Env_findQ env n = SOME ci ==> !psi rho.
  ?tt. CL_Denotes L (CL_Model_cvalOf L a) env psi rho (CL_ConstantInfo_toConstantVal ci).type tt /\
    L.Mem (CL_Model_cvalOf L a n psi) tt
Proof
  rpt strip_tac >>
  drule_all_then assume_tac bridge_decl_wf >>
  drule_all_then assume_tac bridge_decl_read >>
  qpat_x_assum `!phi. ?t. _` (qspec_then `psi` strip_assume_tac) >>
  qexists_tac `CL_Semantics_interp L rho t` >>
  fs [CL_ConstWF_def] >>
  conj_tac
  >- (irule bridge_denote_closed >> metis_tac [bridge_closed])
  >- (bridge_st CL_Model_interp_cvalOf (qspec_then `a` mp_tac) >>
      impl_tac >- metis_tac [bridge_closed] >>
      disch_then (qspecl_then [`n`,`psi`,`rho`] (SUBST1_TAC o SYM)) >> simp[])
QED

Theorem bridge_decl_defn[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a lf ==>
  !n cv v hint. CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
  !psi rho. CL_Denotes L (CL_Model_cvalOf L a) env psi rho v (CL_Model_cvalOf L a n psi)
Proof
  rpt strip_tac >>
  drule_all_then assume_tac bridge_decl_wf >>
  drule_then assume_tac CL_Env_findQ_mem >>
  drule_then (SUBST1_TAC o SYM o REWRITE_RULE [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) CL_findQ_name >>
  `?t. CL_Verify_denote a env psi 0 v = SOME t /\ CL_Model_LeafReads L (a cv.name psi) t` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >>
     simp [CL_Model_EnvModelM_def, CL_Model_AcvalDefnInst_def] >> metis_tac[]) >>
  `CL_Denotes L (CL_Model_cvalOf L a) env psi rho v (CL_Semantics_interp L rho t)` by
    (irule bridge_denote_closed >> fs [CL_ConstWF_def] >> metis_tac [bridge_closed]) >>
  `CL_Semantics_interp L rho t = CL_Semantics_interp L rho (a cv.name psi)` by
    (fs [CL_Model_LeafReads_def, CL_Semantics_interp_def]) >>
  metis_tac [CL_Model_interp_cvalOf, bridge_closed]
QED

Theorem bridge_grade_read[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a lf /\
  CL_Env_findQ env n = SOME ci ==>
  !phi k rho.
    CL_Expr_Resolves env (CL_ConstantInfo_toConstantVal ci).type /\
    CL_Model_GradedTele L (CL_Model_cvalOf L a) env phi rho k (CL_ConstantInfo_toConstantVal ci).type
Proof
  strip_tac >> rpt gen_tac >>
  drule_all_then assume_tac bridge_decl_wf >>
  drule_all_then (qspec_then `phi` strip_assume_tac) bridge_decl_read >>
  fs [CL_ConstWF_def] >>
  conj_tac >- metis_tac [CL_resolves_of_denote_closed] >>
  bridge_st CL_Model_gradedTele_of_wd (qspecl_then [`env`,`a`] mp_tac) >>
  impl_tac >- metis_tac [bridge_closed] >>
  disch_then (qspecl_then [`phi`,`k`,`(CL_ConstantInfo_toConstantVal ci).type`,`0`,`t`,`rho`] mp_tac) >>
  simp [CL_Expr_closeN_of_hasFvar, CL_Model_fvarsBelow_zero_of_not_hasFvar]
QED

Theorem bridge_fits_take[local]:
  CL_SetTheory L /\ LENGTH xs = LENGTH pre /\ k <= LENGTH pre /\
  (!b. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b pre) xs (CL_Model_consN xs rho) b) ==>
  !b. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b (TAKE k pre)) (TAKE k xs)
    (CL_Model_consN (TAKE k xs) rho) b
Proof
  strip_tac >>
  `LENGTH (TAKE k xs) = LENGTH (TAKE k pre)` by simp[] >>
  `CL_Model_Fits L cval env phi rho
     (FOLDR CL_Expr_forallE (CL_Expr_sort CL_Level_zero) (TAKE k pre ++ DROP k pre))
     (TAKE k xs ++ DROP k xs) (CL_Model_consN xs rho) (CL_Expr_sort CL_Level_zero)` by simp[] >>
  metis_tac [bridge_fits_prefix]
QED

Theorem bridge_fits_ann[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env a /\ CL_Model_EnvModelM L env a lf /\
  CL_listRel (CL_annEq (CL_Env_findQ env)) ds' ds /\ LENGTH vs = LENGTH ds' /\
  CL_Model_GradedTele L (CL_Model_cvalOf L a) env phi rho (LENGTH ds) (FOLDR CL_Expr_forallE b ds) /\
  (!d. MEM d ds ==> CL_Expr_Resolves env d) /\
  CL_Model_Fits L (CL_Model_cvalOf L a) env phi rho (FOLDR CL_Expr_forallE b' ds') vs rho' b' ==>
  CL_Model_Fits L (CL_Model_cvalOf L a) env phi rho (FOLDR CL_Expr_forallE b ds) vs rho' b
Proof
  strip_tac >>
  `!n cv v hint. CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
     !psi rho. CL_Denotes L (CL_Model_cvalOf L a) env psi rho v (CL_Model_cvalOf L a n psi)` by
    (rpt strip_tac >> drule_all_then (qspecl_then [`psi`,`rho`] ACCEPT_TAC) bridge_decl_defn
      ORELSE metis_tac [bridge_decl_defn]) >>
  `!n ci. CL_Env_findQ env n = SOME ci ==> !psi rho.
     ?tt. CL_Denotes L (CL_Model_cvalOf L a) env psi rho (CL_ConstantInfo_toConstantVal ci).type tt /\
          L.Mem (CL_Model_cvalOf L a n psi) tt` by metis_tac [bridge_decl_mem] >>
  `!d. MEM d ds ==> !sigma. ?X. CL_Denotes L (CL_Model_cvalOf L a) env phi sigma d X` by
    metis_tac [CL_Denotes_of_resolves] >>
  bridge_st CL_Model_fits_annEq (qspecl_then [`CL_Model_cvalOf L a`,`env`,`phi`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ds'`,`ds`,`b'`,`b`,`rho`,`rho'`,`vs`] mp_tac) >> simp[]
QED

(* Lean: ConLeche.fits_rule_transfer  Model_IsModelBridge.lean:309 *)
Theorem CL_fits_rule_transfer:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          (!(rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (nF0:num) (T0:CL_Name).
             CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP nF0 T0) ==>
             (!(pre:CL_Expr list) (rest:CL_Expr).
                CL_Expr_stripPis rP cv.type = SOME (pre, rest) ==>
                (!(p':CL_IotaParts) (p:CL_IotaParts).
                   CL_iotaPartsAt cvj cnP mI rP rl = SOME p ==>
                   CL_listRel CL_Expr_lvlEq p'.fieldDoms p.fieldDoms \/
                   rl.fire = CL_RecRuleFire_plain /\
                   CL_paramsAnnEq (CL_Env_findQ env) cvj cnP cv rl /\
                   CL_listRel (CL_annEq (CL_Env_findQ env)) p'.fieldDoms p.fieldDoms ==>
                   (!(d:CL_Expr). MEM d p.fieldDoms ==> CL_Expr_Resolves env d) ==>
                   (!(B:CL_Expr) (phi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list).
                      LENGTH vs = LENGTH (pre ++ p'.fieldDoms) ==>
                      CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
                        (FOLDR CL_Expr_forallE B (pre ++ p'.fieldDoms))
                        vs
                        rho'
                        B ==>
                      CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
                        (FOLDR CL_Expr_forallE B (pre ++ p.fieldDoms))
                        vs
                        rho'
                        B))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  drule_then strip_assume_tac CL_Model_stripPis_eq_foldr >>
  qpat_x_assum `LENGTH vs = LENGTH (pre ++ _)` (assume_tac o REWRITE_RULE [LENGTH_APPEND]) >>
  (* Split the fit at the shared recursor prefix. *)
  qabbrev_tac `xs = TAKE rP vs` >> qabbrev_tac `fs0 = DROP rP vs` >>
  `xs ++ fs0 = vs` by simp [Abbr`xs`, Abbr`fs0`] >>
  `rP <= LENGTH vs` by decide_tac >>
  `LENGTH xs = rP` by simp [Abbr`xs`, LENGTH_TAKE] >>
  `LENGTH fs0 = LENGTH p'.fieldDoms` by (simp [Abbr`fs0`] >> decide_tac) >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
      (FOLDR CL_Expr_forallE B (pre ++ p'.fieldDoms)) (xs ++ fs0) rho' B` by simp[] >>
  `LENGTH xs = LENGTH pre` by simp[] >>
  `(!b. CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
           (FOLDR CL_Expr_forallE b pre) xs (CL_Model_consN xs rho) b) /\
     CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
           (FOLDR CL_Expr_forallE B p'.fieldDoms) fs0 rho' B` by
    (metis_tac [bridge_fits_prefix]) >>
  qpat_x_assum `xs ++ fs0 = vs` (SUBST1_TAC o SYM) >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
       (FOLDR CL_Expr_forallE B p.fieldDoms) fs0 rho' B` suffices_by
    metis_tac [bridge_fits_prefix] >>
  qpat_x_assum `CL_listRel _ _ _ \/ _` strip_assume_tac
  >- (bridge_st CL_Model_fits_lvlEq (qspecl_then
        [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`p'.fieldDoms`,`p.fieldDoms`,`B`,`B`,
         `CL_Model_consN xs rho`,`rho'`,`fs0`] mp_tac) >> simp[]) >>
  (* The plain rule uses the stored constructor type and the leading recursor parameters. *)
  drule_then (qx_choose_then `pd` (qx_choose_then `ctorBody` (qx_choose_then `concl` strip_assume_tac)))
    CL_iotaPartsAt_inv >>
  drule_then (qx_choose_then `rd` (qx_choose_then `rr` (qx_choose_then `pd'` (qx_choose_then `cc` strip_assume_tac))))
    CL_paramsAnnEq_inv >>
  `cnP <= rP` by
    (qpat_x_assum `LENGTH (CL_RecRule_iotaParams _ _ _) = _` mp_tac >>
     simp [CL_RecRule_iotaParams_def, LENGTH_COUNT_LIST, MIN_DEF] >> decide_tac) >>
  `CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type = cvj.type` by
    simp [CL_RecRule_ctorLevels_def, CL_Expr_instantiateLevelParams_self] >>
  `CL_Expr_stripPis cnP cvj.type = SOME (pd,ctorBody)` by metis_tac[] >>
  `CL_Expr_stripPis cnP cvj.type = SOME (pd',cc)` by metis_tac[] >>
  `CL_Expr_stripPis cnP cv.type = SOME (TAKE cnP pre,FOLDR CL_Expr_forallE rest (DROP cnP pre))` by
    metis_tac [CL_Model_stripPis_take] >>
  `CL_listRel (CL_annEq (CL_Env_findQ env)) (TAKE cnP pre) pd` by metis_tac [SOME_11, PAIR_EQ] >>
  `LENGTH pd = cnP /\ cvj.type = FOLDR CL_Expr_forallE ctorBody pd` by
    metis_tac [CL_Model_stripPis_eq_foldr] >>
  `CL_Expr_instantiateLift ctorBody (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0 =
     FOLDR CL_Expr_forallE concl p.fieldDoms` by metis_tac [CL_Model_stripPis_eq_foldr] >>
  `CL_Expr_Resolves env cvj.type /\
    CL_Model_GradedTele L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
      (LENGTH pd + LENGTH p.fieldDoms) (FOLDR CL_Expr_forallE ctorBody pd)` by
    (drule_all_then (qspecl_then [`phi`,`LENGTH pd + LENGTH p.fieldDoms`,`CL_Model_consN xs rho`] mp_tac)
       (Q.INST [`ci` |-> `CL_ConstantInfo_ctorInfo cvj cnP nF0 T0`] bridge_grade_read) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `!d. MEM d pd ==> CL_Expr_Resolves env d` by metis_tac [CL_Expr_resolves_stripPis] >>
  `CL_Expr_looseBVarsBounded 0 (FOLDR CL_Expr_forallE rest pre)` by
    (drule_all_then mp_tac
       (Q.INST [`ci` |-> `CL_ConstantInfo_recInfo cv mI rP isK rules`] bridge_decl_wf) >>
     simp [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]) >>
  `cnP <= LENGTH xs /\ cnP <= LENGTH pre` by decide_tac >>
  `LENGTH (TAKE cnP xs) = cnP /\ LENGTH (TAKE cnP pre) = cnP` by simp [LENGTH_TAKE] >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi rho
      (FOLDR CL_Expr_forallE (CL_Expr_sort CL_Level_zero) (TAKE cnP pre)) (TAKE cnP xs)
      (CL_Model_consN (TAKE cnP xs) rho) (CL_Expr_sort CL_Level_zero)` by
    metis_tac [bridge_fits_take] >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
      (FOLDR CL_Expr_forallE (CL_Expr_sort CL_Level_zero) (TAKE cnP pre)) (TAKE cnP xs)
      (CL_Model_consN (TAKE cnP xs) (CL_Model_consN xs rho)) (CL_Expr_sort CL_Level_zero)` by
    (bridge_st CL_Model_Fits_shift (qspecl_then
       [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`TAKE cnP pre`,`CL_Expr_sort CL_Level_zero`,`rho`,
        `CL_Model_consN (TAKE cnP xs) rho`,`CL_Model_consN xs rho`,`TAKE cnP xs`,`0`] mp_tac) >>
     simp [EL_TAKE] >> metis_tac [CL_Model_looseBVarsBounded_foldr_dom, ADD_CLAUSES, LESS_LESS_EQ_TRANS]) >>
  `CL_Model_GradedTele L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
      (LENGTH pd) (FOLDR CL_Expr_forallE ctorBody pd)` by
    (bridge_st CL_Model_gradedTele_le (qspecl_then
      [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`LENGTH pd + LENGTH p.fieldDoms`,`LENGTH pd`,
       `CL_Model_consN xs rho`,`FOLDR CL_Expr_forallE ctorBody pd`] mp_tac) >> simp[]) >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
       (FOLDR CL_Expr_forallE ctorBody pd) (TAKE cnP xs)
       (CL_Model_consN (TAKE cnP xs) (CL_Model_consN xs rho)) ctorBody` by
    (irule bridge_fits_ann >> metis_tac[]) >>
  (* Descend past the fitted parameters, then instantiate the graded fields. *)
  `CL_Model_GradedTele L (CL_Model_cvalOf L (FST m)) env phi
      (CL_Model_consN (TAKE cnP xs) (CL_Model_consN xs rho)) (LENGTH p.fieldDoms) ctorBody` by
    (bridge_st CL_Model_gradedTele_descend (qspecl_then
       [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`pd`,`ctorBody`,`CL_Model_consN xs rho`,
        `CL_Model_consN (TAKE cnP xs) (CL_Model_consN xs rho)`,`TAKE cnP xs`,`LENGTH p.fieldDoms`] mp_tac) >> simp[]) >>
  `CL_Model_GradedTele L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
      (LENGTH p.fieldDoms) (FOLDR CL_Expr_forallE concl p.fieldDoms)` by
    (bridge_st CL_Model_gradedTele_inst (qspecl_then
       [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`REVERSE (CL_RecRule_iotaParams rl rP cnP)`,
        `REVERSE (TAKE cnP xs)`,`CL_Model_consN xs rho`] mp_tac) >>
     impl_tac >- simp[] >>
     impl_tac >- metis_tac [bridge_plain_params] >>
     impl_tac >- (simp [CL_RecRule_iotaParams_def, MEM_MAP] >> metis_tac[]) >>
     disch_then (qspecl_then [`LENGTH p.fieldDoms`,`ctorBody`,`0`,`CL_Model_consN xs rho`] mp_tac) >>
     simp [CL_Model_insAt_zero_reverse]) >>
  `CL_Model_GradedTele L (CL_Model_cvalOf L (FST m)) env phi (CL_Model_consN xs rho)
      (LENGTH p.fieldDoms) (FOLDR CL_Expr_forallE B p.fieldDoms)` by
    (bridge_st CL_Model_gradedTele_rebody (qspecl_then
       [`CL_Model_cvalOf L (FST m)`,`env`,`phi`,`p.fieldDoms`,`concl`,`B`,
        `CL_Model_consN xs rho`,`LENGTH p.fieldDoms`] mp_tac) >> simp[]) >>
  irule bridge_fits_ann >> metis_tac[]
QED
