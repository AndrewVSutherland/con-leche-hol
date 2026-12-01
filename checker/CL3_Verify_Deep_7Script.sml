Theory CL3_Verify_Deep_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CL_Verify_InferLemmas_1 CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Shift_1
  CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLeaves_1 CL3_Verify_InferIOLeaves_2
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem major_shift_guard[local]:
  !p d fab major. p <= d /\ CL_Expr_WScoped d fab /\ CL_Expr_WScoped d major ==>
    (((CL_Expr_wscopedB (d + 1) (CL_Expr_shiftFrom p fab) /\
       CL_Expr_looseBVarsBounded 0 (CL_Expr_shiftFrom p fab)) /\
      EVERY (\l. MEM l (CL_Expr_fvarLeaves (CL_Expr_shiftFrom p major)))
        (CL_Expr_fvarLeaves (CL_Expr_shiftFrom p fab))) <=>
     ((CL_Expr_wscopedB d fab /\ CL_Expr_looseBVarsBounded 0 fab) /\
      EVERY (\l. MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves fab)))
Proof
  rpt strip_tac >>
  simp [CL_Expr_wscopedB_shiftFrom, CL_Expr_looseBVarsBounded_shiftFrom] >>
  metis_tac [CL_Expr_fvarLeaves_all_contains_shiftFrom]
QED

Theorem major_shift_const_app[local]:
  !p c us xs. CL_Expr_mkAppN (CL_Expr_const c us) (MAP (CL_Expr_shiftFrom p) xs) =
    CL_Expr_shiftFrom p (CL_Expr_mkAppN (CL_Expr_const c us) xs)
Proof
  simp [CL_Expr_shiftFrom_mkAppN, CL_Expr_shiftFrom_def]
QED

Theorem major_shift_eta_scope[local]:
  !d tmaj major TT j n us.
    CL_Expr_WScoped d tmaj /\ CL_Expr_WScoped d major ==>
    CL_Expr_WScoped d
      (CL_Expr_mkAppN (CL_Expr_const j us)
        (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major n))
Proof
  rpt strip_tac >> irule CL_Expr_WScoped_mkAppN >>
  simp [CL_Expr_WScoped_def, CL_etaFabArgsE_def, CL_etaProjs_def, MEM_MAP, MEM_APPEND] >>
  metis_tac [CL_Expr_WScoped_getAppArgs, CL_Expr_WScoped_def]
QED

Theorem major_shift_map[local]:
  (!f x. CL_Except_map f (CL_Except_ok x) = CL_Except_ok (f x)) /\
  (!f e. CL_Except_map f (CL_Except_error e) = CL_Except_error e)
Proof
  simp [CL_Except_map_def]
QED

val major_shift_claims_tac =
  qpat_x_assum `CL_ShiftClaims _ _ _ _` (fn th =>
    mp_tac (REWRITE_RULE [CL_ShiftClaims_def, CL_InferIOShift_def,
                          CL_WhnfShift_def, CL_DefEqShift_def] th) >>
    assume_tac th >> strip_tac);

Theorem major_shift_bind[local]:
  !p x x' g g'.
    x' = CL_Except_map (CL_Expr_shiftFrom p) x ==>
    (!a. x = CL_Except_ok a ==>
      g' (CL_Expr_shiftFrom p a) = CL_Except_map (CL_Expr_shiftFrom p) (g a)) ==>
    CL_Except_bind x' g' = CL_Except_map (CL_Expr_shiftFrom p) (CL_Except_bind x g)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `x` >> gvs [CL_Except_bind_simps, CL_Except_map_def]
QED

Theorem major_shift_certify[local]:
  !mode eager env fuel p d tmaj fab major.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d tmaj /\ CL_Expr_WScoped d fab /\ CL_Expr_WScoped d major ==>
    (let r = CL_pureFns mode eager env fuel; s = CL_Expr_shiftFrom p in
      CL_Except_bind (CL_Except_map s (r.inferIO d fab)) (\ty.
        CL_Except_bind (r.defeq (d + 1) (s tmaj) ty) (\b.
          if b then CL_Except_bind
            (if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_CheckM r (d + 1) (s fab) (s major)
             else CL_Except_ok T)
            (\ok. if ok then CL_Except_ok (s fab) else CL_Except_ok (s major))
          else CL_Except_ok (s major))) =
      CL_Except_map s (CL_Except_bind (r.inferIO d fab) (\ty.
        CL_Except_bind (r.defeq d tmaj ty) (\b.
          if b then CL_Except_bind
            (if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_CheckM r d fab major
             else CL_Except_ok T)
            (\ok. if ok then CL_Except_ok fab else CL_Except_ok major)
          else CL_Except_ok major))))
Proof
  rpt gen_tac >> strip_tac >> simp [GSYM CL_inferTypeIO_def, GSYM CL_isDefEqCore_def] >>
  major_shift_claims_tac >>
  irule major_shift_bind >> conj_tac
  >- (rpt strip_tac >>
      `CL_Expr_WScoped d a` by metis_tac [CL_inferTypeIO_WScoped] >>
      `CL_isDefEqCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p tmaj)
         (CL_Expr_shiftFrom p a) = CL_isDefEqCore mode eager env fuel d tmaj a`
        by metis_tac [] >>
      simp [] >> irule CL_bind_rel_eq >> simp [] >>
      rpt strip_tac >> rename1 `CL_isDefEqCore _ _ _ _ _ _ _ = CL_Except_ok b` >>
      Cases_on `b` >> simp [major_shift_map] >>
      `CL_proofIrrel_CheckM (CL_pureFns mode eager env fuel) (d + 1)
         (CL_Expr_shiftFrom p fab) (CL_Expr_shiftFrom p major) =
       CL_proofIrrel_CheckM (CL_pureFns mode eager env fuel) d fab major`
        by metis_tac [CL_proofIrrel_shift] >>
      simp [] >> irule CL_bind_rel_eq >> simp [] >>
      rpt strip_tac >> rename1 `_ = CL_Except_ok ok` >> Cases_on `ok` >> simp [major_shift_map])
  >> metis_tac []
QED

Theorem major_shift_and_args[local]:
  !p xs TT major.
    MAP (CL_Expr_shiftFrom p) xs ++
      [CL_Expr_proj TT 0 (CL_Expr_shiftFrom p major);
       CL_Expr_proj TT 1 (CL_Expr_shiftFrom p major)] =
    MAP (CL_Expr_shiftFrom p) (xs ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])
Proof
  simp [MAP_APPEND, CL_Expr_shiftFrom_def]
QED

val major_shift_prefix_tac =
  simp [GSYM CL_inferTypeIO_def, GSYM CL_whnf_def] >>
  irule major_shift_bind >> conj_tac >|
  [rpt strip_tac >> rename1 `CL_inferTypeIO _ _ _ _ _ _ = CL_Except_ok t0` >>
   `CL_Expr_WScoped d t0` by metis_tac [CL_inferTypeIO_WScoped] >>
   simp [] >> irule major_shift_bind >> conj_tac >|
   [rpt strip_tac >> rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok tmaj` >>
    `CL_Expr_WScoped d tmaj` by metis_tac [CL_whnf_WScoped],
    metis_tac []],
   metis_tac []];

val major_shift_head_tac =
  simp [CL_Expr_getAppFn_shiftFrom, CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn tmaj` >>
  simp [CL_Expr_shiftFrom_def, major_shift_map] >>
  TRY (IF_CASES_TAC >> simp [major_shift_map]);

val major_shift_guard_tac =
  qpat_x_assum `CL_Expr_WScoped d (CL_Expr_mkAppN _ _)` (fn hw =>
    assume_tac hw >>
    mp_tac (Q.SPECL [`p:num`, `d:num`, [ANTIQUOTE (rand (concl hw))], `major:CL_Expr`]
      major_shift_guard)) >>
  impl_tac >- simp [] >>
  disch_then (fn th => ONCE_REWRITE_TAC [th]);

val major_shift_finish_tac =
  major_shift_guard_tac >>
  IF_CASES_TAC >> simp [major_shift_map] >>
  irule (SIMP_RULE bool_ss [LET_THM, GSYM CL_inferTypeIO_def] major_shift_certify) >> simp [];

(* Lean: ConLeche.majorToCtor_shift  Verify_Deep.lean:1079 *)
Theorem CL_majorToCtor_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
          CL_Expr_WScoped d major ==>
          CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) recName isK rules
            (CL_Expr_shiftFrom p major) =
            CL_Except_map (CL_Expr_shiftFrom p)
              (CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env d recName isK rules major)))
Proof
  rpt strip_tac >> major_shift_claims_tac >>
  simp [CL_majorToCtor_CheckM_def, CL_isCtorApp_shiftFrom] >>
  Cases_on `CL_isCtorApp env major` >> simp [major_shift_map] >>
  Cases_on `rules` >> simp [major_shift_map] >>
  rename1 `case rest of [] => _ | _ => _` >>
  Cases_on `rest` >> simp [major_shift_map] >>
  rename1 `CL_Env_findQ env (rl:CL_RecRule).ctor` >>
  Cases_on `CL_Env_findQ env rl.ctor` >> simp [major_shift_map] >>
  rename1 `CL_Env_findQ env (rl:CL_RecRule).ctor = SOME ci` >>
  Cases_on `ci` >> simp [major_shift_map] >>
  rename1 `CL_Env_findQ env (rl:CL_RecRule).ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` >>
  Cases_on `CL_Env_findQ env TT` >> simp [major_shift_map] >>
  rename1 `CL_Env_findQ env TT = SOME ciT` >>
  Cases_on `ciT` >> simp [major_shift_map] >>
  rename1 `CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps)` >>
  Cases_on `isK` >> simp []
  >- ((* K rescue *)
      major_shift_prefix_tac >> major_shift_head_tac >>
      IF_CASES_TAC >> simp [major_shift_map, GSYM MAP_TAKE, major_shift_const_app] >>
      rename1 `CL_Expr_getAppFn tmaj = CL_Expr_const c us` >>
      `CL_Expr_WScoped d (CL_Expr_mkAppN (CL_Expr_const rl.ctor us)
                           (TAKE cnP (CL_Expr_getAppArgs tmaj)))` by
         (irule CL_Expr_WScoped_mkAppN >> simp [CL_Expr_WScoped_def] >>
          metis_tac [CL_Expr_WScoped_getAppArgs, MEM_TAKE]) >>
      major_shift_finish_tac) >>
  Cases_on `CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps` >> simp []
  >- ((* And-only rescue *)
      Cases_on `TT = CL_andName` >> simp [major_shift_map] >>
      major_shift_prefix_tac >> major_shift_head_tac >>
      PURE_REWRITE_TAC [major_shift_and_args] >> PURE_REWRITE_TAC [major_shift_const_app] >>
      rename1 `CL_Expr_getAppFn tmaj = CL_Expr_const c us` >>
      `CL_Expr_WScoped d (CL_Expr_mkAppN (CL_Expr_const rl.ctor us)
        (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj CL_andName 0 major; CL_Expr_proj CL_andName 1 major]))` by
        (irule CL_Expr_WScoped_mkAppN >> simp [CL_Expr_WScoped_def, MEM_APPEND] >>
         metis_tac [CL_Expr_WScoped_getAppArgs, CL_Expr_WScoped_def]) >>
      major_shift_finish_tac) >>
  (* Structure eta rescue *)
  rename1 `_ = SOME tbl` >>
  major_shift_prefix_tac >> major_shift_head_tac >>
  irule CL_bind_rel_eq >> simp [] >>
  rpt strip_tac >> rename1 `_ = CL_Except_ok nz` >>
  Cases_on `nz` >> simp [major_shift_map] >>
  PURE_REWRITE_TAC [CL_etaFabArgsE_shift] >> PURE_REWRITE_TAC [major_shift_const_app] >>
  rename1 `CL_Expr_getAppFn tmaj = CL_Expr_const c us` >>
  `CL_Expr_WScoped d (CL_Expr_mkAppN (CL_Expr_const tbl.ctor us)
      (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))` by
    (irule major_shift_eta_scope >> simp []) >>
  major_shift_guard_tac >> IF_CASES_TAC >> simp [major_shift_map]
QED
