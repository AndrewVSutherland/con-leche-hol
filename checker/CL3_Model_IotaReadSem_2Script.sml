Theory CL3_Model_IotaReadSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Verify_Denote_Lemmas_1 CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Verify_Shift CL_Verify_Abstract_1 CL_Verify_Shift_1 CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CLT3_Kernel_Inductives_IotaRead CLT_SetModel_Ops CLT3_Kernel_ExprOps
  CL3_Verify_Close_1 CL3_Denotes_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4 CL3_Model_RuleEqsSound_5
  CL3_Model_RuleEqsSound_6 CL3_Model_IndTele_1 CL3_Model_IotaReadSem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.gradedTele_of_wd  Model_IotaReadSem.lean:288 *)
Theorem CL_Model_gradedTele_of_wd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(phi:CL_Name -> num) (n:num) (e:CL_Expr) (d:num) (ta:CL_Term_Term) (rho:num -> 'V).
          CL_Verify_denote acval env phi d e = SOME ta ==>
          CL_Expr_fvarsBelow d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Semantics_WellDenoted L rho ta ==>
          CL_Model_GradedTele L (CL_Model_cvalOf L acval) env phi rho n (CL_Expr_closeN d e 0)))
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> ntac 6 gen_tac >>
  qid_spec_tac `rho` >> qid_spec_tac `ta` >> qid_spec_tac `d` >>
  qid_spec_tac `e` >> qid_spec_tac `n` >> Induct >>
  simp [CL_Model_GradedTele_def] >>
  Cases_on `e` >> simp [CL_Expr_closeN_def, CL_Model_GradedTele_def] >>
  rpt gen_tac >> ntac 4 strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs [] >>
  fs [CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def,
      CL_Semantics_WellDenoted_def] >>
  conj_tac
  >- metis_tac [CL_Model_appsApply_of_wd] >>
  rpt strip_tac >>
  rename1 `CL_Verify_denote acval env phi d a = SOME tA` >>
  rename1 `CL_Verify_denote acval env phi (d + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0) = SOME tB` >>
  rename1 `CL_Denotes L _ env phi rho (CL_Expr_closeN d a 0) X` >>
  rename1 `L.Mem x X` >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
     (CL_Expr_closeN d a 0) (CL_Semantics_interp L rho tA)` by
    metis_tac [CL_Model_Denotes_of_denote] >>
  `X = CL_Semantics_interp L rho tA` by metis_tac [CL_Denotes_functional] >>
  gvs [] >>
  qpat_x_assum `!e d ta rho. _`
    (qspecl_then [`CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0`,
                 `d + 1`, `tB`, `CL_Semantics_cons x rho`] mp_tac) >>
  `CL_Expr_looseBVarsBounded (0 + 1) b` by simp [] >>
  imp_res_tac CL_Expr_closeN_instantiate1 >>
  simp [CL_Model_push_eq_cons] >>
  metis_tac [CL_Expr_fvarsBelow_instantiate1, CL_looseBVarsBounded_instantiate1]
QED

Theorem iotaread_fits_cons_iff[local]:
  CL_Model_Fits L cval env phi rho (CL_Expr_forallE a b) (x::xs) rho' r <=>
    ?A. CL_Denotes L cval env phi rho a A /\ L.Mem x A /\
        CL_Model_Fits L cval env phi (CL_push x rho) b xs rho' r
Proof
  simp [Once CL_Model_Fits_cases]
QED

(* Lean: ConLeche.Model.fits_lvlEq  Model_IotaReadSem.lean:318 *)
Theorem CL_Model_fits_lvlEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ds':CL_Expr list) (ds:CL_Expr list) (b':CL_Expr) (b:CL_Expr) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list).
       CL_listRel CL_Expr_lvlEq ds' ds ==>
       LENGTH vs = LENGTH ds' ==>
       CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b' ds') vs rho' b' ==>
       CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b ds) vs rho' b)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `ds'` >>
  rpt gen_tac >> Cases_on `ds` >> Cases_on `vs` >> simp [CL_listRel_def] >> simp [] >>
  simp [iotaread_fits_cons_iff] >> rpt strip_tac >>
  metis_tac [CL_Model_Fits_nil, CL_Model_Fits_nil_inv, CL_Model_Denotes_lvlEq]
QED

(* Lean: ConLeche.Model.fits_annEq  Model_IotaReadSem.lean:344 *)
Theorem CL_Model_fits_annEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env psi rho v (cval n psi))) ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             ?(TT:'V).
               CL_Denotes L cval env psi rho (CL_ConstantInfo_toConstantVal ci).type TT /\
               L.Mem (cval n psi) TT)) ==>
       (!(ds':CL_Expr list) (ds:CL_Expr list) (b':CL_Expr) (b:CL_Expr) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list).
          CL_listRel (CL_annEq (CL_Env_findQ env)) ds' ds ==>
          LENGTH vs = LENGTH ds' ==>
          CL_Model_GradedTele L cval env phi rho (LENGTH ds) (FOLDR CL_Expr_forallE b ds) ==>
          (!(d:CL_Expr). MEM d ds ==> (!(sigma:num -> 'V). ?(X:'V). CL_Denotes L cval env phi sigma d X)) ==>
          CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b' ds') vs rho' b' ==>
          CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b ds) vs rho' b))
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> ntac 2 disch_tac >>
  Induct_on `ds'` >> rpt gen_tac >> Cases_on `ds` >> Cases_on `vs` >> simp [CL_listRel_def] >>
  simp [CL_Model_GradedTele_def, iotaread_fits_cons_iff] >> rpt strip_tac
  >- metis_tac [CL_Model_Fits_nil, CL_Model_Fits_nil_inv] >>
  rename1 `CL_annEq _ a' a` >>
  rename1 `CL_Model_Fits L cval env phi (CL_push x rho) _ _ _ _` >>
  qpat_assum `!d. _ ==> !sigma. ?X. CL_Denotes L cval env phi sigma d X`
    (qspec_then `a` (qspec_then `rho` strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  rename1 `CL_Denotes L cval env phi rho a C` >>
  sg `L.Mem x C`
  >- (qspecl_then [`cval`, `env`, `phi`] mp_tac
        (UNDISCH (Q.SPEC `L` CL_Model_annEq_mem)) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
      disch_then (qspecl_then [`a'`, `a`] mp_tac) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
      disch_then (qspec_then `rho` mp_tac) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
      disch_then (qspecl_then [`A`, `C`, `x`] mp_tac) >> simp []) >>
  qexists_tac `C` >> simp [] >>
  rename1 `CL_Model_Fits L cval env phi (CL_push x rho) (FOLDR CL_Expr_forallE b' ds') xs rho' b'` >>
  rename1 `CL_listRel (CL_annEq (CL_Env_findQ env)) ds' ds` >>
  qpat_x_assum `!ds b' b rho rho' vs. _`
    (qspecl_then [`ds`, `b'`, `b`, `CL_push x rho`, `rho'`, `xs`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.gradedTele_rebody  Model_IotaReadSem.lean:370 *)
Theorem CL_Model_gradedTele_rebody:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ds:CL_Expr list) (b:CL_Expr) (b':CL_Expr) (rho:num -> 'V) (n:num).
       n <= LENGTH ds ==>
       CL_Model_GradedTele L cval env phi rho n (FOLDR CL_Expr_forallE b ds) ==>
       CL_Model_GradedTele L cval env phi rho n (FOLDR CL_Expr_forallE b' ds))
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `ds` >>
  rpt gen_tac >> Cases_on `n` >> simp [CL_Model_GradedTele_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.gradedTele_descend  Model_IotaReadSem.lean:379 *)
Theorem CL_Model_gradedTele_descend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ds:CL_Expr list) (b:CL_Expr) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list) (n:num).
       LENGTH vs = LENGTH ds ==>
       CL_Model_GradedTele L cval env phi rho (LENGTH ds + n) (FOLDR CL_Expr_forallE b ds) ==>
       CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b ds) vs rho' b ==>
       CL_Model_GradedTele L cval env phi rho' n b)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `ds` >>
  ntac 3 gen_tac >> Cases_on `vs` >>
  simp [ADD_CLAUSES, CL_Model_GradedTele_def, iotaread_fits_cons_iff] >>
  rpt strip_tac
  >- metis_tac [CL_Model_Fits_nil_inv] >>
  rename1 `CL_Model_Fits L cval env phi (CL_push x rho) (FOLDR CL_Expr_forallE b ds) xs rho' b` >>
  qpat_x_assum `!b rho rho' vs n. _`
    (qspecl_then [`b`, `CL_push x rho`, `rho'`, `xs`, `n`] mp_tac) >>
  simp [] >> metis_tac []
QED

Theorem iotaread_inst_bvar[local]:
  (!v. MEM v vs ==> ?k. v = CL_Expr_bvar k) ==>
  ?k. CL_Expr_instantiateLift (CL_Expr_bvar j) vs d = CL_Expr_bvar k
Proof
  strip_tac >> rw [CL_Expr_instantiateLift_def] >>
  `MEM (EL (j - d) vs) vs` by simp [EL_MEM] >>
  res_tac >> simp [CL_Expr_liftLooseBVars_def]
QED

(* Lean: ConLeche.Model.appsApply_inst  Model_IotaReadSem.lean:394 *)
Theorem CL_Model_appsApply_inst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (vs:CL_Expr list) (Ys:'V list) (sigma:num -> 'V).
       LENGTH Ys = LENGTH vs ==>
       (!(j:num). j < LENGTH vs ==> CL_Denotes L cval env phi sigma (EL j vs) (EL j Ys)) ==>
       (!(v:CL_Expr). MEM v vs ==> (?(k:num). v = CL_Expr_bvar k)) ==>
       (!(e:CL_Expr) (d:num) (rho:num -> 'V).
          (!(i:num). rho (i + d) = sigma i) ==>
          CL_Model_AppsApply L cval env phi (CL_Model_insAt d Ys rho) e ==>
          CL_Model_AppsApply L cval env phi rho (CL_Expr_instantiateLift e vs d)))
Proof
  gen_tac >> disch_tac >> ntac 6 gen_tac >> ntac 3 disch_tac >>
  Induct_on `e` >> simp [CL_Model_AppsApply_def]
  >- (rpt gen_tac >>
      `?k. CL_Expr_instantiateLift (CL_Expr_bvar n) vs d = CL_Expr_bvar k` by
        metis_tac [iotaread_inst_bvar] >>
      simp [CL_Model_AppsApply_def]) >>
  simp [CL_Expr_instantiateLift_def, CL_Model_AppsApply_def] >>
  rpt strip_tac >>
  `!i. rho (i + d) = sigma i` by metis_tac [ADD_COMM] >>
  metis_tac [CL_Model_Denotes_instantiateLift_inv]
QED

(* Lean: ConLeche.Model.gradedTele_inst  Model_IotaReadSem.lean:423 *)
Theorem CL_Model_gradedTele_inst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (vs:CL_Expr list) (Ys:'V list) (sigma:num -> 'V).
       LENGTH Ys = LENGTH vs ==>
       (!(j:num). j < LENGTH vs ==> CL_Denotes L cval env phi sigma (EL j vs) (EL j Ys)) ==>
       (!(v:CL_Expr). MEM v vs ==> (?(k:num). v = CL_Expr_bvar k)) ==>
       (!(n:num) (e:CL_Expr) (d:num) (rho:num -> 'V).
          (!(i:num). rho (i + d) = sigma i) ==>
          CL_Model_GradedTele L cval env phi (CL_Model_insAt d Ys rho) n e ==>
          CL_Model_GradedTele L cval env phi rho n (CL_Expr_instantiateLift e vs d)))
Proof
  gen_tac >> disch_tac >> ntac 6 gen_tac >> ntac 3 disch_tac >>
  Induct_on `n` >> simp [CL_Model_GradedTele_def] >>
  gen_tac >> Cases_on `e`
  >- (rpt gen_tac >>
      `?k. CL_Expr_instantiateLift (CL_Expr_bvar n') vs d = CL_Expr_bvar k` by
        metis_tac [iotaread_inst_bvar] >> simp [CL_Model_GradedTele_def]) >>
  simp [CL_Expr_instantiateLift_def, CL_Model_GradedTele_def] >>
  rpt gen_tac >> ntac 2 strip_tac >>
  `!i. rho (i + d) = sigma i` by metis_tac [ADD_COMM] >>
  conj_tac
  >- metis_tac [CL_Model_appsApply_inst] >>
  rpt strip_tac >>
  rename1 `CL_Denotes L cval env phi rho (CL_Expr_instantiateLift a vs d) X` >>
  rename1 `L.Mem x X` >>
  rename1 `CL_Model_GradedTele L cval env phi (CL_push x rho) n (CL_Expr_instantiateLift b vs (d + 1))` >>
  `CL_Denotes L cval env phi (CL_Model_insAt d Ys rho) a X` by
    metis_tac [CL_Model_Denotes_instantiateLift_inv] >>
  `!i. CL_push x rho (i + (d + 1)) = sigma i` by
    simp [CL_push_def, ADD_CLAUSES, GSYM ADD1] >>
  first_x_assum (qspecl_then [`b`, `d + 1`, `CL_push x rho`] mp_tac) >>
  simp [] >> metis_tac [CL_Model_push_insAt]
QED

(* Lean: ConLeche.Model.Fits_shift  Model_IotaReadSem.lean:457 *)
Theorem CL_Model_Fits_shift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ds:CL_Expr list) (b:CL_Expr) (rho:num -> 'V) (rho':num -> 'V) (sigma:num -> 'V) (vs:'V list) (k:num).
       LENGTH vs = LENGTH ds ==>
       (!(i:num). i < LENGTH ds ==> CL_Expr_looseBVarsBounded (k + i) (EL i ds)) ==>
       (!(i:num). i < k ==> rho i = sigma i) ==>
       CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b ds) vs rho' b ==>
       CL_Model_Fits L cval env phi sigma (FOLDR CL_Expr_forallE b ds) vs (CL_Model_consN vs sigma) b)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `ds` >>
  ntac 4 gen_tac >> Cases_on `vs` >>
  simp [CL_Model_consN_def, iotaread_fits_cons_iff, CL_Model_Fits_nil,
        GSYM CL_Model_push_eq_cons] >> rpt strip_tac >>
  rename1 `CL_Model_Fits L cval env phi (CL_push x rho) (FOLDR CL_Expr_forallE b ds) xs rho' b` >>
  rename1 `CL_Denotes L cval env phi rho a A` >>
  `CL_Expr_looseBVarsBounded k a` by
    (qpat_assum `!i. i < _ ==> CL_Expr_looseBVarsBounded _ _`
      (qspec_then `0` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EL]))) >>
  `CL_Denotes L cval env phi sigma a A` by
    metis_tac [CL_Model_Denotes_congr_below] >>
  qexists_tac `A` >> simp [] >>
  qpat_x_assum `!b rho rho' sigma vs k. _`
    (qspecl_then [`b`, `CL_push x rho`, `rho'`, `CL_push x sigma`, `xs`, `SUC k`] mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_assum `!i. i < SUC (LENGTH ds) ==> CL_Expr_looseBVarsBounded _ _`
        (qspec_then `SUC i` (mp_tac o SIMP_RULE (srw_ss()) [ADD_CLAUSES, EL])) >>
      simp [ADD_CLAUSES]) >>
  impl_tac >- (Cases_on `i` >> simp [CL_push_def]) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  simp []
QED

(* Lean: ConLeche.Model.gradedTele_le  Model_IotaReadSem.lean:482 *)
Theorem CL_Model_gradedTele_le:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (m:num) (n:num) (rho:num -> 'V) (TT:CL_Expr).
       n <= m ==>
       CL_Model_GradedTele L cval env phi rho m TT ==>
       CL_Model_GradedTele L cval env phi rho n TT)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `m` >>
  rpt gen_tac >> Cases_on `n` >> simp [CL_Model_GradedTele_def] >>
  Cases_on `TT` >> simp [CL_Model_GradedTele_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.stripPis_take  Model_IotaReadSem.lean:495 *)
Theorem CL_Model_stripPis_take:
  !(e:CL_Expr) (k:num) (j:num) (ds:CL_Expr list) (b:CL_Expr).
    CL_Expr_stripPis k e = SOME (ds, b) ==>
    j <= k ==>
    CL_Expr_stripPis j e = SOME (TAKE j ds, FOLDR CL_Expr_forallE b (DROP j ds))
Proof
  rpt strip_tac >> drule CL_Model_stripPis_eq_foldr >> strip_tac >> gvs [] >>
  qspecl_then [`TAKE j ds`, `FOLDR CL_Expr_forallE b (DROP j ds)`] mp_tac
    CL_Model_stripPis_foldr >>
  simp [LENGTH_TAKE, MIN_DEF, GSYM FOLDR_APPEND, TAKE_DROP]
QED
