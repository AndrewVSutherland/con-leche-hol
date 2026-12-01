Theory CL3_Verify_Deep_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_ExprOps CL_Verify_StrLitExpr_1 CLT_Verify_EnvWF CLT3_Kernel_Core
  CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5
  CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem prepareMajor_major_scoped[local]:
  CL_Expr_WScoped d e /\
  CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env d recName isK rules e =
    CL_Except_ok m ==> CL_Expr_WScoped d m
Proof
  strip_tac >>
  drule (SIMP_RULE (srw_ss()) [CL_majorToCtorFueled_def] CL_majorToCtor_inv) >>
  metis_tac [CL_Expr_WScoped_of_wscopedB]
QED

Theorem prepareMajor_lit_scoped[local]:
  CL_EnvWF env /\ CL_Expr_WScoped d e /\
  CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env d e =
    CL_Except_ok m ==> CL_Expr_WScoped d m
Proof
  strip_tac >>
  drule (SIMP_RULE (srw_ss()) [CL_litMajorToCtorFueled_def] CL_litMajorToCtorFueled_inv) >>
  strip_tac >> gvs [] >>
  metis_tac [CL_litToCtorIfNat_WScoped, CL_whnf_WScoped, CL_strLitToConstructor_WScoped]
QED


Theorem prepareMajor_tail_shift[local]:
  CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\ CL_Expr_WScoped d e ==>
  (if CL_isCtorApp env (CL_Expr_shiftFrom p e) /\ ~CL_Expr_isNatSuccApp (CL_Expr_shiftFrom p e) then
     CL_Except_ok (CL_Expr_shiftFrom p e)
   else CL_Except_bind (CL_whnf mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e)) (\m0.
          CL_Except_bind (CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env (d + 1) m0) (\m1.
            CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) recName isK rules m1))) =
  CL_Except_map (CL_Expr_shiftFrom p)
   (if CL_isCtorApp env e /\ ~CL_Expr_isNatSuccApp e then CL_Except_ok e
    else CL_Except_bind (CL_whnf mode eager env fuel d e) (\m0.
           CL_Except_bind (CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env d m0) (\m1.
             CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env d recName isK rules m1)))
Proof
  strip_tac >> simp [CL_isCtorApp_shiftFrom, CL_isNatSuccApp_shiftFrom] >>
  IF_CASES_TAC >- simp [CLT3_PreludeTheory.CL_Except_map_def] >> simp [] >>
  irule CL_bind_rel >> qexists_tac `CL_Expr_shiftFrom p` >> simp [] >> conj_tac
  >- (rpt strip_tac >>
      rename1 `CL_whnf mode eager env fuel d e = CL_Except_ok m0` >>
      `CL_Expr_WScoped d m0` by metis_tac [CL_whnf_WScoped] >>
      irule CL_bind_rel >> qexists_tac `CL_Expr_shiftFrom p` >> simp [] >> conj_tac
      >- (rpt strip_tac >>
          rename1 `CL_litMajorToCtor_CheckM _ env d m0 = CL_Except_ok m1` >>
          `CL_Expr_WScoped d m1` by metis_tac [prepareMajor_lit_scoped] >>
          metis_tac [CL_majorToCtor_shift]) >>
      metis_tac [CL_litMajorToCtor_shift]) >>
  fs [CL_ShiftClaims_def, CL_WhnfShift_def] >> metis_tac []
QED

(* Lean: ConLeche.prepareMajor_shift  Verify_Deep.lean:1454 *)
Theorem CL_prepareMajor_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
          CL_Expr_WScoped d major ==>
          CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) recName isK rules
            (CL_Expr_shiftFrom p major) =
            CL_Except_map (CL_Expr_shiftFrom p)
              (CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env d recName isK rules major)))
Proof
  rpt strip_tac >> Cases_on `isK` >>
  simp [CL_prepareMajor_CheckM_def, CL_isStrLit_shiftFrom, CL_Except_bind_simps,
        CL3_Verify_Knot_2Theory.CL_whnf_def]
  >- (irule CL_bind_rel >> qexists_tac `CL_Expr_shiftFrom p` >> simp [CL_isCtorApp_shiftFrom] >> conj_tac
      >- (rpt strip_tac >>
          rename1 `CL_majorToCtor_CheckM _ _ _ _ _ _ _ _ = CL_Except_ok m1` >>
          `CL_Expr_WScoped d m1` by metis_tac [prepareMajor_major_scoped] >>
          IF_CASES_TAC
          >- (simp [] >> metis_tac [CL_litMajorToCtor_shift]) >>
          simp [CLT3_PreludeTheory.CL_Except_map_def]) >>
      metis_tac [CL_majorToCtor_shift]) >>
  IF_CASES_TAC >> simp []
  >- (irule prepareMajor_tail_shift >> simp []) >>
  irule CL_bind_rel >> qexists_tac `CL_Expr_shiftFrom p` >> simp [] >> conj_tac
  >- (rpt strip_tac >> irule prepareMajor_tail_shift >>
      metis_tac [prepareMajor_major_scoped]) >>
  metis_tac [CL_majorToCtor_shift]
QED
