Theory CL3_Verify_Deep_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT3_Kernel_Env CL_Verify_StrLitExpr_1 CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT_Verify_EnvWF
  CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3
  CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9
  CL3_Verify_Deep_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep11_map_result:
  CL_Except_map f (CL_Except_ok a) = CL_Except_ok (f a) /\
  CL_Except_map f (CL_Except_error err) = CL_Except_error err
Proof
  simp [CL_Except_map_def]
QED

Theorem deep11_bind_expr:
  !(p:num) (x:(CL_CheckError, CL_Expr) CL_Except) x' g g'.
    x' = CL_Except_map (CL_Expr_shiftFrom p) x /\
    (!a. x = CL_Except_ok a ==>
         g' (CL_Expr_shiftFrom p a) = CL_Except_map (CL_Expr_shiftFrom p) (g a)) ==>
    CL_Except_bind x' g' = CL_Except_map (CL_Expr_shiftFrom p) (CL_Except_bind x g)
Proof
  rpt gen_tac >> Cases_on `x` >> simp [CL_Except_map_def, CL_Except_bind_def] >>
  strip_tac >> simp [CL_Except_bind_def, GSYM CL_Except_map_def]
QED

Theorem deep11_bind_opt:
  !(p:num) (x:(CL_CheckError, CL_Expr option) CL_Except) x' g g'.
    x' = CL_Except_map (OPTION_MAP (CL_Expr_shiftFrom p)) x /\
    (!a. x = CL_Except_ok a ==>
         g' (OPTION_MAP (CL_Expr_shiftFrom p) a) = CL_Except_map (CL_Expr_shiftFrom p) (g a)) ==>
    CL_Except_bind x' g' = CL_Except_map (CL_Expr_shiftFrom p) (CL_Except_bind x g)
Proof
  rpt gen_tac >> Cases_on `x` >> simp [CL_Except_map_def, CL_Except_bind_def] >>
  strip_tac >> simp [CL_Except_bind_def, GSYM CL_Except_map_def]
QED

Theorem deep11_inst_shift:
  !mode eager env fuel c p d v b.
    CL_WhnfCoreShift mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d v /\ CL_Expr_WScoped d b ==>
    CL_whnfCore mode eager env fuel (d + 1)
      (CL_Expr_instantiate1 (CL_Expr_shiftFrom p b) (CL_Expr_shiftFrom p v) 0) c =
    CL_Except_map (CL_Expr_shiftFrom p)
      (CL_whnfCore mode eager env fuel d (CL_Expr_instantiate1 b v 0) c)
Proof
  REWRITE_TAC [GSYM CL_Expr_shiftFrom_instantiate1_gen] >>
  rw [CL_WhnfCoreShift_def] >> metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

Theorem deep11_iota:
  !mode eager env fuel c p d f a.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d f /\ CL_Expr_WScoped d a ==>
    CL_Except_bind
      (CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1)
        (CL_Expr_app (CL_Expr_shiftFrom p f) (CL_Expr_shiftFrom p a)))
      (\res. case res of NONE => CL_Except_ok (CL_Expr_app (CL_Expr_shiftFrom p f) (CL_Expr_shiftFrom p a))
                    | SOME e => CL_whnfCore mode eager env fuel (d + 1) e c) =
    CL_Except_map (CL_Expr_shiftFrom p)
      (CL_Except_bind
        (CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env d (CL_Expr_app f a))
        (\res. case res of NONE => CL_Except_ok (CL_Expr_app f a)
                      | SOME e => CL_whnfCore mode eager env fuel d e c))
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d (CL_Expr_app f a)` by simp [CL_Expr_WScoped_def] >>
  match_mp_tac deep11_bind_opt >> conj_tac
  >- (simp [GSYM (List.nth (CONJUNCTS CL_Expr_shiftFrom_def,4))] >>
      metis_tac [CL_iotaRec_shift]) >>
  Cases >> simp [deep11_map_result, CL_Expr_shiftFrom_def] >>
  strip_tac >>
  drule_all_then assume_tac CL_iotaRec_WScoped >>
  qpat_x_assum `CL_ShiftClaims _ _ _ _` mp_tac >>
  simp [CL_ShiftClaims_def, CL_WhnfCoreShift_def] >> metis_tac []
QED

Theorem deep11_proj:
  !mode eager env fuel c p d sn i pe r.
    CL_EnvWF env /\ CL_ShiftClaims mode eager env fuel /\ p <= d /\
    CL_Expr_WScoped d r ==>
    CL_Except_bind
      (CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env (d + 1) sn i
        (CL_Expr_shiftFrom p r))
      (\res. case res of NONE => CL_Except_ok (CL_Expr_proj sn i (CL_Expr_shiftFrom p pe))
                    | SOME e => CL_whnfCore mode eager env fuel (d + 1) e c) =
    CL_Except_map (CL_Expr_shiftFrom p)
      (CL_Except_bind
        (CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env d sn i r)
        (\res. case res of NONE => CL_Except_ok (CL_Expr_proj sn i pe)
                      | SOME e => CL_whnfCore mode eager env fuel d e c))
Proof
  rpt strip_tac >> match_mp_tac deep11_bind_opt >> conj_tac
  >- (metis_tac [CL_reduceProjCore_shift]) >>
  Cases >> simp [deep11_map_result, CL_Expr_shiftFrom_def] >>
  strip_tac >>
  qmatch_goalsub_rename_tac `CL_whnfCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p result) c` >>
  `CL_Expr_WScoped d result` by
    (mp_tac (Q.SPECL [`mode`, `eager`, `env`, `fuel`, `d`, `sn`, `i`, `r`, `result`,
      `CL_Expr_WScoped d`] CL_reduceProjCore_pres) >> BETA_TAC >>
     impl_tac >- ACCEPT_TAC (Q.SPEC `d` CL_Expr_WScoped_getAppArgs) >>
     impl_tac >- (rpt strip_tac >> drule_all CL_whnf_WScoped >> simp []) >>
     simp [CL_reduceProjCoreFueled_def, CL_strLitToConstructor_WScoped]) >>
  qpat_x_assum `CL_ShiftClaims _ _ _ _` mp_tac >>
  simp [CL_ShiftClaims_def, CL_WhnfCoreShift_def] >> metis_tac []
QED

(* Lean: ConLeche.whnfCore_step  Verify_Deep.lean:1646 *)
Theorem CL_whnfCore_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> CL_WhnfCoreShift mode eager env (fuel + 1)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  REWRITE_TAC [CL_WhnfCoreShift_def, CL_whnfCore_succ] >>
  rpt strip_tac >> Cases_on `e` >>
  gvs [CL_Expr_WScoped_def, CL_Expr_shiftFrom_def, CL_whnfCoreBody_CheckM_def,
       CL3_Verify_Knot_2Theory.CL_whnfCore_def, CL3_Verify_Knot_2Theory.CL_whnf_def] >>
  simp [deep11_map_result, CL_Expr_shiftFrom_def] >>
  TRY (CHANGED_TAC (IF_CASES_TAC >> simp [CL_whnfCoreBody_CheckM_def]) >> NO_TAC) >>
  TRY (irule deep11_inst_shift >> fs [CL_ShiftClaims_def] >> NO_TAC)
  >- (match_mp_tac deep11_bind_expr >> conj_tac
      >- (fs [CL_ShiftClaims_def, CL_WhnfCoreShift_def] >> metis_tac []) >>
      gen_tac >> strip_tac >>
      `CL_Expr_WScoped d a` by metis_tac [CL_whnfCore_WScoped] >>
      qmatch_goalsub_rename_tac `CL_iotaRec_CheckM _ _ _ d (CL_Expr_app _ arg)` >>
      mp_tac (Q.SPECL [`mode`, `eager`, `env`, `fuel`, `c`, `p`, `d`, `a`, `arg`] deep11_iota) >>
      impl_tac >- asm_rewrite_tac [] >>
      Cases_on `a` >> simp [CL_Expr_shiftFrom_def] >>
      TRY (IF_CASES_TAC >> simp [] >> NO_TAC) >>
      disch_tac >> irule deep11_inst_shift >> fs [CL_ShiftClaims_def, CL_Expr_WScoped_def])
  >- (Cases_on `c` >> simp [] >> match_mp_tac deep11_bind_expr >> BETA_TAC >> conj_tac
      >- (fs [CL_ShiftClaims_def, CL_WhnfCoreShift_def] >> metis_tac [])
      >- (rpt strip_tac >> irule deep11_proj >> metis_tac [CL_whnfCore_WScoped])
      >- (fs [CL_ShiftClaims_def, CL_WhnfShift_def] >> metis_tac [])
      >- (rpt strip_tac >> irule deep11_proj >> metis_tac [CL_whnf_WScoped]))
QED
