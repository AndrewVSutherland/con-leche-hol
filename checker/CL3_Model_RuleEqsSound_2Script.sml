Theory CL3_Model_RuleEqsSound_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_IsModel CLT3_Kernel_ExprOps
  CLT3_Kernel_Inductives_IotaRead CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_Laws
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_OpenVars CLT_Verify_Denote_VClosed CLT_Verify_Level CLT_Verify_Shift
  CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Univ CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_SetModel_Ops CL_SetModel_Ops_1 CLT_SetTheory_Derive_TypeU CL_Verify_Denote_Lemmas_1
  CL_Model_Env_Laws_1 CL_Verify_Abstract_1 CL_Verify_Shift_1 CL3_Denotes_1 CL3_Model_Denotes_1
  CL3_Model_Denotes_2 CL3_Model_IndTele_1 CL3_Verify_Close_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_Model_RuleEqsSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem push_aligned:
  !(rho:num -> 'V) sigma d x.
    (!i. rho (i + d) = sigma i) ==>
    (!i. CL_push x rho (i + (d + 1)) = sigma i)
Proof
  rpt strip_tac >> `i + (d + 1) = SUC (i + d)` by decide_tac >>
  simp [CL_push_def] >> metis_tac [ADD_COMM]
QED

val invert_denotes =
  DISCH_THEN (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [Once CL_Denotes_cases]);

(* Lean: ConLeche.Model.Denotes_instantiateLift_inv  Model_RuleEqsSound.lean:299 *)
Theorem CL_Model_Denotes_instantiateLift_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (vs:CL_Expr list) (Ys:'V list) (sigma:num -> 'V).
       LENGTH Ys = LENGTH vs ==>
       (!(j:num). j < LENGTH vs ==> CL_Denotes L cval env phi sigma (EL j vs) (EL j Ys)) ==>
       (!(e:CL_Expr) (d:num) (rho:num -> 'V) (X:'V).
          (!(i:num). rho (i + d) = sigma i) ==>
          CL_Denotes L cval env phi rho (CL_Expr_instantiateLift e vs d) X ==>
          CL_Denotes L cval env phi (CL_Model_insAt d Ys rho) e X))
Proof
  gen_tac >> strip_tac >> ntac 6 gen_tac >>
  disch_tac >> disch_tac >> Induct >>
  simp [CL_Expr_instantiateLift_def]
  >- (rpt gen_tac >> strip_tac >>
      rename1 `CL_Denotes L cval env phi (CL_Model_insAt d Ys rho) (CL_Expr_bvar i) X` >>
      Cases_on `i < d` >> simp []
      >- (invert_denotes >> gvs [] >> simp [Once CL_Denotes_cases, CL_Model_insAt_def]) >>
      Cases_on `i < d + LENGTH vs /\ 0 < LENGTH vs` >> simp []
      >- (strip_tac >>
          `i - d < LENGTH vs` by fs [] >>
          `CL_Model_skipAt 0 d rho = sigma` by simp [FUN_EQ_THM, CL_Model_skipAt_def] >>
          `CL_Denotes L cval env phi sigma (EL (i - d) vs) X` by
            metis_tac [CL_Model_Denotes_liftLooseBVars_inv] >>
          `X = EL (i - d) Ys` by metis_tac [CL_Denotes_functional] >>
          simp [Once CL_Denotes_cases, CL_Model_insAt_def]) >>
      invert_denotes >> gvs [] >> simp [Once CL_Denotes_cases, CL_Model_insAt_def])
  >- simp [Once CL_Denotes_cases]
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [CL_Denotes_sort])
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >> metis_tac [CL_Denotes_const])
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >> metis_tac [CL_Denotes_app])
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >>
      match_mp_tac CL_Denotes_lam >> conj_tac >- (metis_tac [ADD_COMM]) >>
      rw [CL_Model_push_insAt] >>
      `!i. CL_push x rho ((d + 1) + i) = sigma i` by (metis_tac [push_aligned, ADD_COMM]) >>
      (metis_tac [ADD_COMM]))
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >>
      match_mp_tac CL_Denotes_pi >> conj_tac >- (metis_tac [ADD_COMM]) >>
      rw [CL_Model_push_insAt] >>
      `!i. CL_push x rho ((d + 1) + i) = sigma i` by (metis_tac [push_aligned, ADD_COMM]) >>
      (metis_tac [ADD_COMM]))
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >>
      match_mp_tac CL_Denotes_letE >>
      rename1 `CL_Denotes L cval env phi (CL_push Y rho) _ _` >>
      qexists_tac `Y` >> conj_tac >- (metis_tac [ADD_COMM]) >>
      simp [CL_Model_push_insAt] >>
      `!i. CL_push Y rho ((d + 1) + i) = sigma i` by (metis_tac [push_aligned, ADD_COMM]) >>
      (metis_tac [ADD_COMM]))
  >- metis_tac [CL_Model_Denotes_lit_any]
  >- (rpt gen_tac >> strip_tac >> invert_denotes >> gvs [] >> metis_tac [CL_Denotes_proj_table])
QED

(* Lean: ConLeche.Model.tele_inhabited_of  Model_RuleEqsSound.lean:364 *)
Theorem CL_Model_tele_inhabited_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ds:CL_Expr list) (rho:num -> 'V) (body:CL_Expr) (P:'V).
       CL_Denotes L cval env phi rho (FOLDR CL_Expr_forallE body ds) P ==>
       (!(vs:'V list) (rho':num -> 'V) (Y:'V).
          LENGTH vs = LENGTH ds ==>
          CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE body ds) vs rho' body ==>
          CL_Denotes L cval env phi rho' body Y ==>
          L.Mem Y (CL_SetTheory_univZero L) /\ L.Mem (CL_SetTheory_pt L) Y) ==>
       L.Mem P (CL_SetTheory_univZero L) /\ L.Mem (CL_SetTheory_pt L) P)
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on `ds`
  >- (simp [] >> metis_tac [CL_Model_Fits_nil]) >>
  simp [] >> rpt gen_tac >>
  DISCH_THEN (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [Once CL_Denotes_cases]) >>
  gvs [] >> strip_tac >>
  rename1 `CL_SetModel_piV L A B` >>
  `!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L) /\
                      L.Mem (CL_SetTheory_pt L) (B x)` by
    (gen_tac >> strip_tac >>
     first_x_assum (qspecl_then [`CL_push x rho`, `body`, `B x`] mp_tac) >>
     impl_tac >- metis_tac [] >>
     disch_then irule >> rpt strip_tac >>
     first_x_assum (qspecl_then [`x::vs`, `rho'`, `Y`] mp_tac) >>
     simp [] >> metis_tac [CL_Model_Fits_cons]) >>
  conj_tac
  >- (`CL_SetModel_piV L A B = CL_SetModel_piR L 0 A B` by
        (irule CL_SetModel_piV_eq_zero >> metis_tac []) >>
      simp [CL_SetModel_piR_zero_mem_univZero]) >>
  `!x. L.Mem x A ==> CL_SetTheory_IsTy L (B x)` by
     (simp [CL_SetTheory_IsTy_def] >> metis_tac []) >>
  metis_tac [CL_SetModel_pt_mem_piV_iff]
QED

(* Lean: ConLeche.Model.Fits.nil_inv  Model_RuleEqsSound.lean:384 *)
Theorem CL_Model_Fits_nil_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V) (TT:CL_Expr) (R:CL_Expr).
       CL_Model_Fits L cval env phi rho TT [] rho' R ==> rho' = rho /\ R = TT)
Proof
  rpt gen_tac >> strip_tac >> simp [Once CL_Model_Fits_cases]
QED

(* Lean: ConLeche.Model.Fits.append  Model_RuleEqsSound.lean:426 *)
Theorem CL_Model_Fits_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (rho1:num -> 'V) (rho':num -> 'V) (TT:CL_Expr) (R:CL_Expr) (R':CL_Expr) (vs:'V list) (ws:'V list).
       CL_Model_Fits L cval env phi rho TT vs rho1 R ==>
       CL_Model_Fits L cval env phi rho1 R ws rho' R' ==>
       CL_Model_Fits L cval env phi rho TT (vs ++ ws) rho' R')
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  `!rho TT vs rho1 R. CL_Model_Fits L cval env phi rho TT vs rho1 R ==>
     !ws rho' R'. CL_Model_Fits L cval env phi rho1 R ws rho' R' ==>
       CL_Model_Fits L cval env phi rho TT (vs ++ ws) rho' R'`
    by (ho_match_mp_tac CL_Model_Fits_ind >>
        simp [] >> metis_tac [CL_Model_Fits_cons]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Fits.split  Model_RuleEqsSound.lean:434 *)
Theorem CL_Model_Fits_split:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V) (TT:CL_Expr) (R:CL_Expr) (vs:'V list) (ws:'V list).
       CL_Model_Fits L cval env phi rho TT (vs ++ ws) rho' R ==>
       (?(rho1:num -> 'V) (R1:CL_Expr).
          CL_Model_Fits L cval env phi rho TT vs rho1 R1 /\ CL_Model_Fits L cval env phi rho1 R1 ws rho' R))
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  `!vs rho rho' TT R ws. CL_Model_Fits L cval env phi rho TT (vs ++ ws) rho' R ==>
     ?rho1 R1. CL_Model_Fits L cval env phi rho TT vs rho1 R1 /\
               CL_Model_Fits L cval env phi rho1 R1 ws rho' R`
    by (Induct >- (simp [] >> metis_tac [CL_Model_Fits_nil]) >>
        simp [] >> rpt gen_tac >>
        DISCH_THEN (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [Once CL_Model_Fits_cases]) >>
        metis_tac [CL_Model_Fits_cons]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.stripPis_isSome_instantiate1  Model_RuleEqsSound.lean:485 *)
Theorem CL_Model_stripPis_isSome_instantiate1:
  !(n:num) (e:CL_Expr) (v:CL_Expr) (c:num).
    IS_SOME (CL_Expr_stripPis n e) ==> IS_SOME (CL_Expr_stripPis n (CL_Expr_instantiate1 e v c))
Proof
  Induct >> Cases >> simp [CL_Expr_stripPis_def, CL_Expr_instantiate1_def, IS_SOME_MAP]
QED

(* Lean: ConLeche.Model.Fits_of_teleFit  Model_RuleEqsSound.lean:497 *)
Theorem CL_Model_Fits_of_teleFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num) (xs:'V list) (d:num) (e:CL_Expr) (ta:CL_Term_Term) (rho:num -> 'V) (Y:'V).
          CL_Verify_denote acval env phi d e = SOME ta ==>
          CL_Expr_fvarsBelow d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          IS_SOME (CL_Expr_stripPis (LENGTH xs) e) ==>
          CL_Model_TeleFit L rho ta xs Y ==>
          (?(rho':num -> 'V) (R:CL_Expr).
             CL_Model_Fits L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN d e 0) xs rho' R /\
             CL_Denotes L (CL_Model_cvalOf L acval) env phi rho' R Y)))
Proof
  gen_tac >> strip_tac >> gen_tac >> strip_tac >> ntac 2 gen_tac >>
  Induct_on `xs`
  >- (simp [CL_Expr_stripPis_def] >> rpt strip_tac >>
      qpat_x_assum `CL_Model_TeleFit _ _ _ [] _`
        (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >>
      gvs [] >> metis_tac [CL_Model_Fits_nil, CL_Model_Denotes_of_denote]) >>
  simp [] >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_stripPis_def, IS_SOME_MAP, CL_Expr_fvarsBelow_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_closeN_def] >>
  DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP CL_Verify_denote_forallE_inv) >>
  gvs [] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_::_) _`
    (STRIP_ASSUME_TAC o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >>
  gvs [] >>
  rename1 `CL_Verify_denote acval env phi d ty = SOME A` >>
  rename1 `CL_Verify_denote acval env phi (d + 1)
            (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME B` >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
       (CL_Expr_closeN d ty 0) (CL_Semantics_interp L rho A)` by
      (irule CL_Model_Denotes_of_denote >> metis_tac []) >>
  qpat_x_assum `!d e ta rho Y. _`
    (qspecl_then [`d + 1`, `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0`, `B`,
                  `CL_Semantics_cons h rho`, `Y`] mp_tac) >>
  `CL_Expr_looseBVarsBounded 0
      (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0)` by
      (mp_tac (Q.SPECL [`d`, `ty`, `bd`, `0`] CL_looseBVarsBounded_instantiate1) >> fs []) >>
  rpt (impl_tac >- metis_tac [CL_Expr_fvarsBelow_instantiate1,
                              CL_Model_stripPis_isSome_instantiate1]) >>
  rpt strip_tac >>
  `CL_Expr_closeN (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) 0 =
      CL_Expr_closeN d bd 1` by
     (mp_tac (Q.SPECL [`d`, `ty`, `bd`, `0`] CL_Expr_closeN_instantiate1) >> simp []) >>
  gvs [GSYM CL_Model_push_eq_cons] >> metis_tac [CL_Model_Fits_cons]
QED

(* Lean: ConLeche.Model.stripPis_eq_foldr  Model_RuleEqsSound.lean:532 *)
Theorem CL_Model_stripPis_eq_foldr:
  !(k:num) (e:CL_Expr) (ds:CL_Expr list) (b:CL_Expr).
    CL_Expr_stripPis k e = SOME (ds, b) ==> e = FOLDR CL_Expr_forallE b ds /\ LENGTH ds = k
Proof
  Induct >- simp [CL_Expr_stripPis_def] >>
  Cases >> simp [CL_Expr_stripPis_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `p` strip_assume_tac) >>
  PairCases_on `p` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.stripPis_foldr  Model_RuleEqsSound.lean:549 *)
Theorem CL_Model_stripPis_foldr:
  !(ds:CL_Expr list) (b:CL_Expr). CL_Expr_stripPis (LENGTH ds) (FOLDR CL_Expr_forallE b ds) = SOME (ds, b)
Proof
  Induct >> simp [CL_Expr_stripPis_def]
QED

(* Lean: ConLeche.Model.looseBVarsBounded_foldr_body  Model_RuleEqsSound.lean:557 *)
Theorem CL_Model_looseBVarsBounded_foldr_body:
  !(ds:CL_Expr list) (b:CL_Expr) (j:num).
    CL_Expr_looseBVarsBounded j (FOLDR CL_Expr_forallE b ds) ==> CL_Expr_looseBVarsBounded (j + LENGTH ds) b
Proof
  Induct >> simp [CL_Expr_looseBVarsBounded_def] >>
  rpt gen_tac >> strip_tac >>
  `j + SUC (LENGTH ds) = (j + 1) + LENGTH ds` by decide_tac >>
  metis_tac []
QED

(* Lean: ConLeche.Model.looseBVarsBounded_foldr_dom  Model_RuleEqsSound.lean:566 *)
Theorem CL_Model_looseBVarsBounded_foldr_dom:
  !(ds:CL_Expr list) (b:CL_Expr) (j:num).
    CL_Expr_looseBVarsBounded j (FOLDR CL_Expr_forallE b ds) ==>
    (!(i:num). i < LENGTH ds ==> CL_Expr_looseBVarsBounded (j + i) (EL i ds))
Proof
  Induct >> simp [CL_Expr_looseBVarsBounded_def] >>
  rpt gen_tac >> strip_tac >> Cases >> simp [] >> strip_tac >>
  `j + SUC n = (j + 1) + n` by decide_tac >>
  metis_tac []
QED

(* Lean: ConLeche.Model.hasFvar_foldr_body  Model_RuleEqsSound.lean:579 *)
Theorem CL_Model_hasFvar_foldr_body:
  !(ds:CL_Expr list) (b:CL_Expr). ~CL_Expr_hasFvar (FOLDR CL_Expr_forallE b ds) ==> ~CL_Expr_hasFvar b
Proof
  Induct >> simp [CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.fvarsBelow_foldr_body  Model_RuleEqsSound.lean:587 *)
Theorem CL_Model_fvarsBelow_foldr_body:
  !(ds:CL_Expr list) (b:CL_Expr) (d:num).
    CL_Expr_fvarsBelow d (FOLDR CL_Expr_forallE b ds) ==> CL_Expr_fvarsBelow d b
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def] >> metis_tac []
QED
