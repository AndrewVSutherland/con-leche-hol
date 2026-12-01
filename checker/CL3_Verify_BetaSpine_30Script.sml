Theory CL3_Verify_BetaSpine_30
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CL3_Kernel_TypeChecker_1 CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22
  CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26
  CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem snoc_pi_ok[local]:
  CL_inferSpine_CheckM r d (CL_Expr_forallE dom body) acc (a :: rest) =
    CL_Except_ok v <=>
  ?ta. r.infer d a = CL_Except_ok ta /\
       CL_defeqArg_CheckM r d a ta (CL_Expr_instantiateList dom acc 0) = CL_Except_ok T /\
       CL_inferSpine_CheckM r d body (a :: acc) rest = CL_Except_ok v
Proof
  simp [CL_inferSpine_pi_CheckM, CL_inferSpinePi_CheckM_def,
        CL_Except_bind_ok, CL_Except_bind_simps, COND_RAND, COND_RATOR]
QED

Theorem snoc_whnf_ok[local]:
  (!dom body. ty <> CL_Expr_forallE dom body) ==>
  (CL_inferSpine_CheckM r d ty acc (a :: rest) = CL_Except_ok v <=>
   ?dom body ta. r.whnf d (CL_Expr_instantiateList ty acc 0) =
                    CL_Except_ok (CL_Expr_forallE dom body) /\
      r.infer d a = CL_Except_ok ta /\
      CL_defeqArg_CheckM r d a ta dom = CL_Except_ok T /\
      CL_inferSpine_CheckM r d body [a] rest = CL_Except_ok v)
Proof
  strip_tac >>
  simp [CL_inferSpine_ne_pi_CheckM, CL_inferSpineWhnf_CheckM_def,
        Once CL_Except_bind_ok] >>
  eq_tac
  >- (disch_then (qx_choose_then `ww` strip_assume_tac) >>
      Cases_on `ww` >>
      gvs [CL_Except_bind_ok, CL_Except_bind_simps, COND_RAND, COND_RATOR] >>
      metis_tac [])
  >- (strip_tac >> qexists_tac `CL_Expr_forallE dom body` >>
      simp [CL_Except_bind_simps])
QED

val snoc_infer_mono = REWRITE_RULE [CL_inferTypeCore_def] CL_inferTypeCore_mono;
val snoc_whnf_mono = REWRITE_RULE [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] CL_whnf_mono;
val snoc_whnf_pi = REWRITE_RULE [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] CL_whnf_forallE;

(* Lean: ConLeche.inferSpine_snoc  Verify_BetaSpine.lean:1276 *)
Theorem CL_inferSpine_snoc:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (FF:num) (vres:CL_Expr).
    CL_inferSpine_CheckM (CL_pureFns mode eager env FF) d ty acc (xs ++ [a]) = CL_Except_ok vres ==>
    (?(F':num) (w:CL_Expr).
       CL_inferSpine_CheckM (CL_pureFns mode eager env F') d ty acc xs = CL_Except_ok w /\
       CL_inferStep_CheckM (CL_pureFns mode eager env F') d w a = CL_Except_ok vres)
Proof
  qx_genl_tac [`mode`, `eager`, `env`, `d`] >> Induct_on `xs`
  >- (qx_genl_tac [`ty`, `acc`, `a`, `FF`, `vres`] >> simp [] >>
      Cases_on `?dom body. ty = CL_Expr_forallE dom body`
      >- (gvs [] >>
          simp [snoc_pi_ok, CL_inferSpine_nil_CheckM] >> strip_tac >>
          qexists_tac `FF + 2` >>
          `FF <= FF + 2` by simp [] >>
          `(CL_pureFns mode eager env (FF + 2)).infer d a = CL_Except_ok ta`
            by metis_tac [snoc_infer_mono] >>
          `CL_defeqArg_CheckM (CL_pureFns mode eager env (FF + 2)) d a ta
               (CL_Expr_instantiateList dom acc 0) = CL_Except_ok T`
            by metis_tac [CL_defeqArg_mono] >>
          qspecl_then [`mode`, `eager`, `env`, `FF`, `d`,
                       `CL_Expr_instantiateList dom acc 0`, `CL_Expr_instantiateList body acc 1`]
            assume_tac snoc_whnf_pi >>
          gvs [CL_instList_cons0] >>
          simp [CL_instList_forallE, CL_inferStep_CheckM_def,
                snoc_whnf_pi, CL_Except_bind_simps])
      >- (`!dom body. ty <> CL_Expr_forallE dom body` by metis_tac [] >>
          simp [snoc_whnf_ok, CL_inferSpine_nil_CheckM, CL_instList_single] >> strip_tac >>
          qexists_tac `FF` >>
          gvs [] >>
          simp [CL_inferStep_CheckM_def, CL_Except_bind_simps]))
  >- (qx_genl_tac [`h`, `ty`, `acc`, `a`, `FF`, `vres`] >> simp [] >>
      Cases_on `?dom body. ty = CL_Expr_forallE dom body`
      >- (gvs [] >> simp [snoc_pi_ok] >> strip_tac >>
          qpat_x_assum `!ty acc a FF vres. _`
            (qspecl_then [`body`, `h :: acc`, `a`, `FF`, `vres`] mp_tac) >>
          simp [] >> strip_tac >>
          rename1 `CL_inferStep_CheckM (CL_pureFns mode eager env F1) d w a = _` >>
          qexistsl_tac [`MAX FF F1`, `w`] >>
          `FF <= MAX FF F1 /\ F1 <= MAX FF F1` by (rw [MAX_DEF] >> decide_tac) >>
          simp [snoc_pi_ok] >> conj_tac
          >- (qexists_tac `ta` >>
              rpt conj_tac >| [metis_tac [snoc_infer_mono], metis_tac [CL_defeqArg_mono], metis_tac [CL_inferSpine_mono]])
          >- metis_tac [CL_inferStep_mono])
      >- (`!dom body. ty <> CL_Expr_forallE dom body` by metis_tac [] >>
          simp [snoc_whnf_ok] >> strip_tac >>
          qpat_x_assum `!ty acc a FF vres. _`
            (qspecl_then [`body`, `[h]`, `a`, `FF`, `vres`] mp_tac) >>
          simp [] >> strip_tac >>
          rename1 `CL_inferStep_CheckM (CL_pureFns mode eager env F1) d w a = _` >>
          qexistsl_tac [`MAX FF F1`, `w`] >>
          `FF <= MAX FF F1 /\ F1 <= MAX FF F1` by (rw [MAX_DEF] >> decide_tac) >>
          simp [snoc_whnf_ok] >> conj_tac
          >- (qexistsl_tac [`dom`, `body`, `ta`] >>
              rpt conj_tac >| [metis_tac [snoc_whnf_mono], metis_tac [snoc_infer_mono],
                     metis_tac [CL_defeqArg_mono], metis_tac [CL_inferSpine_mono]])
          >- metis_tac [CL_inferStep_mono]))
QED
