Theory CL3_Verify_Deep_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CL_Verify_InferLemmas_2 CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CL_Verify_Shift_1 CLT_Kernel_Env CLT_Verify_EnvWF CLT3_Kernel_Core CLT_Verify_Shift CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Deep_1
  CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7
  CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deep12_map_simps[local]:
  (CL_Except_map f (CL_Except_error err) = CL_Except_error err) /\
  (CL_Except_map f (CL_Except_ok x) = CL_Except_ok (f x))
Proof
  simp [CL_Except_map_def]
QED

(* Lean: ConLeche.whnfLoop_shift  Verify_Deep.lean:1754 *)
Theorem CL_whnfLoop_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(n:num) (p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_whnfLoop_CheckM (CL_pureFns mode eager env fuel) env (d + 1) n (CL_Expr_shiftFrom p e) =
            CL_Except_map (CL_Expr_shiftFrom p)
              (CL_whnfLoop_CheckM (CL_pureFns mode eager env fuel) env d n e)))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  Induct_on `n` >- simp [CL_whnfLoop_CheckM_def, deep12_map_simps] >>
  rpt strip_tac >>
  simp [CL_whnfLoop_CheckM_def, CL_whnfStep_CheckM_def] >>
  `CL_whnfCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) F =
   CL_Except_map (CL_Expr_shiftFrom p) (CL_whnfCore mode eager env fuel d e F)` by
    (qpat_x_assum `CL_ShiftClaims _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_ShiftClaims_def, CL_WhnfCoreShift_def]) >>
     disch_then (mp_tac o Q.SPECL [`F`, `p`, `d`] o CONJUNCT1) >> simp []) >>
  qpat_x_assum `CL_whnfCore _ _ _ _ _ _ _ = CL_Except_map _ _`
    (fn th => REWRITE_TAC [REWRITE_RULE [CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def] th]) >>
  Cases_on `(CL_pureFns mode eager env fuel).whnfCore F d e` >>
  simp [deep12_map_simps, CL_Except_bind_simps] >>
  rename1 `(CL_pureFns _ _ _ _).whnfCore F d e = CL_Except_ok e1` >>
  `CL_Expr_WScoped d e1` by metis_tac [REWRITE_RULE [CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def] CL_whnfCore_WScoped] >>
  `CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e1) =
   CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
     (CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env d e1)` by
    (qspecl_then [`mode`, `eager`, `env`, `fuel`] mp_tac CL_reduceNat_shift >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then (qspecl_then [`p`, `d`] mp_tac) >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then (qspec_then `e1` match_mp_tac) >> FIRST_ASSUM ACCEPT_TAC) >>
  asm_rewrite_tac [] >>
  Cases_on `CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env d e1` >>
  simp [deep12_map_simps, CL_Except_bind_simps] >>
  rename1 `CL_reduceNat_CheckM _ _ d e1 = CL_Except_ok opt` >>
  Cases_on `opt`
  >- (`CL_unfoldDefinition env (CL_Expr_shiftFrom p e1) =
       OPTION_MAP (CL_Expr_shiftFrom p) (CL_unfoldDefinition env e1)` by
        metis_tac [CL_unfoldDefinition_shiftFrom] >>
      Cases_on `CL_unfoldDefinition env e1` >> simp [deep12_map_simps] >>
      metis_tac [CL_unfoldDefinition_WScoped]) >>
  rename1 `CL_reduceNat_CheckM _ _ d e1 = CL_Except_ok (SOME e2)` >>
  `CL_Expr_WScoped d e2` by
    (qspecl_then [`mode`, `eager`, `env`, `fuel`, `d`, `e1`, `e2`] mp_tac CL_reduceNat_inv >>
     simp [CL_reduceNatFueled_def] >> strip_tac >> gvs [CL_Expr_WScoped_def]) >>
  Cases_on `CL_Expr_isLit e2` >> simp [CL_isLit_shiftFrom, deep12_map_simps] >>
  metis_tac []
QED

(* Lean: ConLeche.whnf_step  Verify_Deep.lean:1791 *)
Theorem CL_whnf_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> CL_WhnfShift mode eager env (fuel + 1)
Proof
  rw [CL_WhnfShift_def, CL_whnf_succ, CL_whnfBody_CheckM_def] >>
  metis_tac [CL_whnfLoop_shift]
QED
