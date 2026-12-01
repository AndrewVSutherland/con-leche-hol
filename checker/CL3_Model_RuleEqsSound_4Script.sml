Theory CL3_Model_RuleEqsSound_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Model_Env_Laws CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_SetTheory_Core
  CLT_SetModel_Ops CL_Semantics_Interp_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT3_Kernel_ExprOps
  CLT_Verify_Denote_OpenVars CLT_Term_Subst CL_Semantics_Kit_1 CL_Verify_Denote_OpenRevDenote_1
  CLT_Verify_Denote_VClosed CLT_Kernel_Env CLT_Verify_Shift CLT_Verify_Denote CLT3_IsModel CLT_Kernel_CoreDefs
  CLT_SetTheory_Derive_Univ CLT_Kernel_Level CLT_Verify_Level CL3_Model_IndTele_1 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Close_1 CL3_Denotes_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.insAt_zero_reverse  Model_RuleEqsSound.lean:834 *)
Theorem CL_Model_insAt_zero_reverse:
  !(L:'V list) (rho:num -> 'V). CL_Model_insAt 0 (REVERSE L) rho = CL_Model_consN L rho
Proof
  rw [FUN_EQ_THM, CL_Model_insAt_def] >>
  Cases_on `x < LENGTH L` >>
  simp [CL_Model_consN_lt, CL_Model_consN_ge, EL_REVERSE] >>
  TRY (rename1 `EL (PRE (LENGTH L - j)) L = _` >>
       `PRE (LENGTH L - j) = LENGTH L - 1 - j` by decide_tac >> simp [])
QED

(* Lean: ConLeche.Model.TeleFit.app_mem  Model_RuleEqsSound.lean:842 *)
Theorem CL_Model_TeleFit_app_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (vs:'V list) (rest:'V).
       CL_Model_TeleFit L rho TT vs rest ==>
       (!(f:'V). L.Mem f (CL_Semantics_interp L rho TT) ==> L.Mem (FOLDL (CL_SetTheory_app L) f vs) rest))
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac CL_Model_TeleFit_ind >>
  simp [FOLDL, CL_Semantics_interp_pi] >> rpt strip_tac >>
  first_x_assum irule >> drule_all CL_SetModel_app_mem_piV >> simp []
QED

(* Lean: ConLeche.Model.stripPis_foldr_add  Model_RuleEqsSound.lean:851 *)
Theorem CL_Model_stripPis_foldr_add:
  !(ds:CL_Expr list) (b:CL_Expr) (k:num).
    CL_Expr_stripPis (LENGTH ds + k) (FOLDR CL_Expr_forallE b ds) =
      OPTION_MAP (\(p:CL_Expr list # CL_Expr). (ds ++ FST p, SND p)) (CL_Expr_stripPis k b)
Proof
  Induct_on `ds` >> simp [CL_Expr_stripPis_def, ADD_CLAUSES] >>
  ONCE_REWRITE_TAC [ADD_COMM] >> simp [OPTION_MAP_COMPOSE, combinTheory.o_DEF] >>
  rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM, FORALL_PROD]
QED

(* Lean: ConLeche.Model.openFvarList  Model_RuleEqsSound.lean:862 *)
Definition CL_Model_openFvarList_def:
  (CL_Model_openFvarList : num -> CL_Expr list) (n:num) =
    MAP (\(j:num). CL_Expr_fvar j (CL_Expr_sort CL_Level_zero)) (COUNT_LIST n)
End

(* Lean: ConLeche.Model.revBVarList  Model_RuleEqsSound.lean:865 *)
Definition CL_Model_revBVarList_def:
  (CL_Model_revBVarList : num -> CL_Expr list) (n:num) =
    MAP (\(j:num). CL_Expr_bvar (n - 1 - j)) (COUNT_LIST n)
End

(* Lean: ConLeche.Model.instantiate1_instantiateLift_fvars  Model_RuleEqsSound.lean:868 *)
Theorem CL_Model_instantiate1_instantiateLift_fvars:
  !(n:num) (e:CL_Expr) (c:num).
    CL_Expr_instantiate1 (CL_Expr_instantiateLift e (CL_Model_openFvarList n) c)
      (CL_Expr_fvar n (CL_Expr_sort CL_Level_zero))
      c =
      CL_Expr_instantiateLift e (CL_Model_openFvarList (n + 1)) c
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLift_def, CL_Expr_instantiate1_def] >>
  rpt gen_tac >>
  rename1 `CL_Expr_instantiate1 (if i < c then _ else _) _ c = _` >>
  simp [CL_Model_openFvarList_def, LENGTH_COUNT_LIST, CL_Expr_instantiateLift_def] >>
  Cases_on `i < c` >-
    (`i <> c /\ ~(c < i)` by decide_tac >> simp [CL_Expr_instantiate1_def]) >>
  Cases_on `i - c < n` >-
    (`i - c < n + 1` by decide_tac >>
     simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST, CL_Expr_liftLooseBVars_def, CL_Expr_instantiate1_def]) >>
  Cases_on `i - c = n` >-
    (`i - n = c /\ i - c < n + 1` by decide_tac >>
     simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST, CL_Expr_liftLooseBVars_def, CL_Expr_instantiate1_def]) >>
  `~(i - c < n + 1) /\ i - n <> c /\ c < i - n /\ i - n - 1 = i - (n + 1)` by decide_tac >>
  simp [CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.openRev_eq_instantiateLift  Model_RuleEqsSound.lean:897 *)
Theorem CL_Model_openRev_eq_instantiateLift:
  !(n:num) (e:CL_Expr). CL_Verify_openRev 0 n e = CL_Expr_instantiateLift e (CL_Model_openFvarList n) 0
Proof
  Induct_on `n` >> simp [CL_Verify_openRev_def] >-
    simp [CL_Model_openFvarList_def, COUNT_LIST_def, CL_Expr_instantiateLift_nil] >>
  simp [CL_Model_instantiate1_instantiateLift_fvars, ADD1]
QED

(* Lean: ConLeche.Model.closeN_instantiateLift_fvars  Model_RuleEqsSound.lean:907 *)
Theorem CL_Model_closeN_instantiateLift_fvars:
  !(n:num) (e:CL_Expr) (c:num).
    ~CL_Expr_hasFvar e ==>
    CL_Expr_closeN n (CL_Expr_instantiateLift e (CL_Model_openFvarList n) c) c =
      CL_Expr_instantiateLift e (CL_Model_revBVarList n) c
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_hasFvar_def, CL_Expr_instantiateLift_def, CL_Expr_closeN_def] >>
  rpt gen_tac >>
  rename1 `CL_Expr_closeN n (if i < c then _ else _) c = _` >>
  simp [CL_Model_openFvarList_def, CL_Model_revBVarList_def, LENGTH_COUNT_LIST] >>
  Cases_on `i < c` >> simp [CL_Expr_closeN_def] >>
  Cases_on `i - c < n` >>
  simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST, CL_Expr_liftLooseBVars_def, CL_Expr_closeN_def] >>
  AP_TERM_TAC >> decide_tac
QED

(* Lean: ConLeche.Model.interp_instRevChain  Model_RuleEqsSound.lean:952 *)
Theorem CL_Model_interp_instRevChain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(zs:CL_Term_Term list) (X:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_interp L sigma (CL_Term_Term_instRevChain zs X) =
         CL_Semantics_interp L (CL_Model_consN (REVERSE (MAP (CL_Semantics_interp L sigma) zs)) sigma) X)
Proof
  gen_tac >> strip_tac >> Induct_on `zs` >>
  simp [CL_Term_Term_instRevChain_def, CL_Model_consN_def,
        CL_Semantics_interp_inst, CL_Semantics_interp_liftN,
        CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero,
        CL_Model_consN_append] >>
  `!sigma. CL_Semantics_shiftE (LENGTH zs) 0
      (CL_Model_consN (REVERSE (MAP (CL_Semantics_interp L sigma) zs)) sigma) = sigma` suffices_by simp [] >>
  simp [FUN_EQ_THM, CL_Semantics_shiftE_zero] >> rpt gen_tac >>
  qspecl_then [`REVERSE (MAP (CL_Semantics_interp L sigma) zs)`, `sigma`, `x`]
    mp_tac CL_Model_consN_shift >> simp []
QED

Theorem CL_Model_pinEnv_agree:
  !xs (rho : num -> 'V) sigma i.
    i < LENGTH xs ==>
    CL_Model_insAt 0
      (MAP (\j. CL_Model_consN (REVERSE xs) sigma (LENGTH xs - 1 - j))
        (COUNT_LIST (LENGTH xs)))
      (CL_Model_consN (REVERSE xs) sigma) i = CL_Model_consN xs rho i
Proof
  rpt strip_tac >>
  `LENGTH xs - 1 - i < LENGTH xs` by decide_tac >>
  `LENGTH xs - 1 - (LENGTH xs - 1 - i) = i` by decide_tac >>
  `PRE (LENGTH xs - i) = LENGTH xs - 1 - i` by decide_tac >>
  simp [CL_Model_insAt_def, EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  simp [CL_Model_consN_lt] >> simp [EL_REVERSE]
QED

(* Lean: ConLeche.Model.pin_reading_val  Model_RuleEqsSound.lean:975 *)
Theorem CL_Model_pin_reading_val:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num) (rP:num) (p:CL_Expr).
          ~CL_Expr_hasFvar p ==>
          CL_Expr_looseBVarsBounded rP p ==>
          (!(xs:'V list).
             LENGTH xs = rP ==>
             (!(rho:num -> 'V) (X:'V).
                CL_Denotes L (CL_Model_cvalOf L acval) env phi (CL_Model_consN xs rho) p X ==>
                (!(vpa:CL_Term_Term).
                   CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p) = SOME vpa ==>
                   (!(sigma:num -> 'V). CL_Semantics_interp L (CL_Model_consN (REVERSE xs) sigma) vpa = X))))))
Proof
  rpt strip_tac >>
  `CL_Expr_fvarsBelow 0 p` by simp [CL_Model_fvarsBelow_zero_of_not_hasFvar] >>
  `CL_Expr_fvarsBelow rP (CL_Verify_openRev 0 rP p)` by
    (drule_then (qspec_then `rP` mp_tac) CL_Verify_openRev_fvarsBelow >> simp []) >>
  `CL_Expr_looseBVarsBounded 0 (CL_Verify_openRev 0 rP p)` by
    (irule CL_Verify_openRev_bounded >> simp []) >>
  qabbrev_tac `tau = CL_Model_consN (REVERSE xs) sigma` >>
  qabbrev_tac `Y = CL_Semantics_interp L tau vpa` >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi tau (CL_Expr_closeN rP (CL_Verify_openRev 0 rP p) 0) Y` by
    (unabbrev_all_tac >> irule CL_Model_Denotes_of_denote >> simp []) >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi tau (CL_Expr_instantiateLift p (CL_Model_revBVarList rP) 0) Y` by
    (qpat_x_assum `CL_Denotes _ _ _ _ tau (CL_Expr_closeN _ _ _) Y` mp_tac >>
     simp [CL_Model_openRev_eq_instantiateLift, CL_Model_closeN_instantiateLift_fvars]) >>
  qabbrev_tac `Ys = MAP (\j. tau (rP - 1 - j)) (COUNT_LIST rP)` >>
  `LENGTH (Ys:'V list) = LENGTH (CL_Model_revBVarList rP)` by
    simp [Abbr `Ys`, CL_Model_revBVarList_def, LENGTH_COUNT_LIST] >>
  `!j. j < LENGTH (CL_Model_revBVarList rP) ==>
     CL_Denotes L (CL_Model_cvalOf L acval) env phi tau (EL j (CL_Model_revBVarList rP)) (EL j Ys)` by
    simp [Abbr `Ys`, CL_Model_revBVarList_def, EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST, CL_Denotes_bvar] >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi (CL_Model_insAt 0 Ys tau) p Y` by
    (drule_then
       (qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`,
                     `CL_Model_revBVarList rP`, `Ys`, `tau`] mp_tac)
       CL_Model_Denotes_instantiateLift_inv >>
     simp [] >> disch_then (qspecl_then [`p`, `0`, `tau`, `Y`] mp_tac) >> simp []) >>
  `!i. i < rP ==> CL_Model_insAt 0 Ys tau i = CL_Model_consN xs rho i` by
    (rpt strip_tac >>
     qpat_x_assum `LENGTH xs = rP` (SUBST_ALL_TAC o SYM) >>
     simp [Abbr `Ys`, Abbr `tau`, CL_Model_pinEnv_agree]) >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi (CL_Model_consN xs rho) p Y` by
    (drule_then
       (qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`,
                     `CL_Model_insAt 0 Ys tau`, `p`, `Y`] mp_tac)
       CL_Model_Denotes_congr_below >>
     simp [] >> disch_then (qspecl_then [`rP`, `CL_Model_consN xs rho`] mp_tac) >> simp []) >>
  drule_then
    (qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`,
                  `CL_Model_consN xs rho`, `p`, `Y`, `X`] mp_tac)
    CL_Denotes_functional >> simp []
QED

(* Lean: ConLeche.Model.fvarsBelow_getAppArgs  Model_RuleEqsSound.lean:1005 *)
Theorem CL_Model_fvarsBelow_getAppArgs:
  !(d:num) (e:CL_Expr).
    CL_Expr_fvarsBelow d e ==> (!(x:CL_Expr). MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_fvarsBelow d x)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_getAppArgs_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.piResult_foldr  Model_RuleEqsSound.lean:1016 *)
Theorem CL_Model_piResult_foldr:
  !(ds:CL_Expr list) (b:CL_Expr). CL_Expr_piResult (FOLDR CL_Expr_forallE b ds) = CL_Expr_piResult b
Proof
  Induct_on `ds` >> simp [CL_Expr_piResult_def]
QED

(* Lean: ConLeche.Model.getD_of_lt  Model_RuleEqsSound.lean:1021 *)
Theorem CL_Model_getD_of_lt:
  !(L:'alpha list) (i:num) (d:'alpha). i < LENGTH L ==> CL_List_getD L i d = EL i L
Proof
  simp [CLT_PreludeTheory.CL_List_getD_def, oEL_THM, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.Denotes_bvar_inv  Model_RuleEqsSound.lean:1025 *)
Theorem CL_Model_Denotes_bvar_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (i:num) (X:'V).
       CL_Denotes L cval env phi rho (CL_Expr_bvar i) X ==> X = rho i)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [Once CL_Denotes_cases]
QED

(* Lean: ConLeche.Model.list_split3  Model_RuleEqsSound.lean:1029 *)
Theorem CL_Model_list_split3:
  !(L:'alpha list) (a:num) (b:num).
    LENGTH L = a + b + 1 ==> L = TAKE a L ++ TAKE b (DROP a L) ++ [EL (a + b) L]
Proof
  rpt strip_tac >>
  `LENGTH (DROP b (DROP a L)) = 1` by (simp [LENGTH_DROP] >> decide_tac) >>
  `EL 0 (DROP b (DROP a L)) = EL (a + b) L` by
    (`b < LENGTH (DROP a L) /\ b + a < LENGTH L` by (simp [LENGTH_DROP] >> decide_tac) >>
     ASM_SIMP_TAC std_ss [EL_DROP, ADD_CLAUSES] >> simp [ADD_COMM]) >>
  `DROP b (DROP a L) = [EL (a + b) L]` by
    (qpat_x_assum `LENGTH (DROP b (DROP a L)) = 1` mp_tac >>
     REWRITE_TAC [LENGTH_EQ_1] >>
     disch_then (qx_choose_then `z` (fn th =>
       qpat_x_assum `EL 0 (DROP b (DROP a L)) = _`
         (mp_tac o REWRITE_RULE [th, EL, HD]) >>
       REWRITE_TAC [th] >> simp []))) >>
  `TAKE b (DROP a L) ++ [EL (a + b) L] = DROP a L` by
    (qspecl_then [`b`, `DROP a L`] mp_tac TAKE_DROP >> ASM_REWRITE_TAC []) >>
  ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> ASM_REWRITE_TAC [TAKE_DROP]
QED
