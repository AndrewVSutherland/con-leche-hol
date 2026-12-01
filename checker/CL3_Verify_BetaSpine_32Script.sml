Theory CL3_Verify_BetaSpine_32
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CL3_Kernel_TypeChecker_1 CL3_Verify_Mono_1 CL3_Verify_Mono_3 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11
  CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15
  CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19
  CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23
  CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27
  CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferSpineIO_snoc  Verify_BetaSpine.lean:1608 *)
Theorem CL_inferSpineIO_snoc:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (FF:num) (vres:CL_Expr).
    CL_inferSpineIO_CheckM (CL_pureFns mode eager env FF) d ty acc (xs ++ [a]) = CL_Except_ok vres ==>
    (?(F':num) (w:CL_Expr).
       CL_inferSpineIO_CheckM (CL_pureFns mode eager env F') d ty acc xs = CL_Except_ok w /\
       CL_inferStepIO_CheckM (CL_pureFns mode eager env F') d w a = CL_Except_ok vres)
Proof
  ntac 4 gen_tac >> Induct_on `xs`
  >- (rpt gen_tac >> disch_tac >>
      Cases_on `?dom body. ty = CL_Expr_forallE dom body`
      >- (gvs [CL_inferSpineIO_pi_CheckM, CL_inferSpineIOPi_CheckM_def,
                CL_inferSpineIO_nil_CheckM] >>
          qexists_tac `FF + 2` >>
          simp [CL_inferSpineIO_nil_CheckM, CL_inferStepIO_CheckM_def,
                CL_instList_forallE, CL3_Verify_Knot_2Theory.CL_whnf_def,
                CL_whnf_forallE, CL_ok_bind, CL_instList_cons0]) >>
      gvs [CL_inferSpineIO_ne_pi_CheckM, CL_inferSpineIOWhnf_CheckM_def,
           CL3_Verify_Knot_2Theory.CL_whnf_def, CL_Except_bind_ok] >>
      Cases_on `r1` >> gvs [CL_inferSpineIO_nil_CheckM, CL_instList_single] >>
      qexists_tac `FF` >>
      simp [CL_inferSpineIO_nil_CheckM, CL_inferStepIO_CheckM_def,
            CL3_Verify_Knot_2Theory.CL_whnf_def, CL_ok_bind])
  >- (rpt gen_tac >> disch_tac >>
      Cases_on `?dom body. ty = CL_Expr_forallE dom body`
      >- (gvs [CL_inferSpineIO_pi_CheckM, CL_inferSpineIOPi_CheckM_def] >>
          metis_tac []) >>
      gvs [CL_inferSpineIO_ne_pi_CheckM, CL_inferSpineIOWhnf_CheckM_def,
           CL3_Verify_Knot_2Theory.CL_whnf_def, CL_Except_bind_ok] >>
      Cases_on `r1` >> gvs [] >>
      first_x_assum drule >> strip_tac >>
      rename1 `CL_inferStepIO_CheckM (CL_pureFns mode eager env f1) d w a = _` >>
      rename1 `CL_whnf mode eager env FF d (CL_Expr_instantiateList ty acc 0) =
               CL_Except_ok (CL_Expr_forallE dom body)` >>
      `FF <= MAX FF f1 /\ f1 <= MAX FF f1` by simp [MAX_LE] >>
      qexistsl_tac [`MAX FF f1`, `w`] >>
      conj_tac
      >- (`CL_whnf mode eager env (MAX FF f1) d (CL_Expr_instantiateList ty acc 0) =
             CL_Except_ok (CL_Expr_forallE dom body)` by metis_tac [CL_whnf_mono] >>
          simp [CL_inferSpineIO_ne_pi_CheckM, CL_inferSpineIOWhnf_CheckM_def,
                CL3_Verify_Knot_2Theory.CL_whnf_def, CL_ok_bind] >>
          metis_tac [CL_inferSpineIO_mono]) >>
      metis_tac [CL_inferStepIO_mono])
QED
