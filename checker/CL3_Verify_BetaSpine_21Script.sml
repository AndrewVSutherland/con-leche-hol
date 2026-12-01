Theory CL3_Verify_BetaSpine_21
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL_Verify_InferLemmas_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel_snoc  Verify_BetaSpine.lean:665 *)
Theorem CL_betaPeel_snoc:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (xs:CL_Expr list) (t:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (FF:num) (vres:CL_Expr).
    CL_betaPeel_CheckM mode (CL_pureFns mode eager env FF) env d
      (\(x:CL_Expr). CL_whnfCore mode eager env FF d x c)
      t
      acc
      (xs ++ [a]) =
      CL_Except_ok vres ==>
    (?(F':num) (w:CL_Expr).
       CL_betaPeel_CheckM mode (CL_pureFns mode eager env F') env d
         (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
         t
         acc
         xs =
         CL_Except_ok w /\
       CL_appStep_CheckM mode (CL_pureFns mode eager env F') env d
         (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
         w
         a =
         CL_Except_ok vres)
Proof
  ntac 5 gen_tac >> Induct_on `xs` >> simp [APPEND] >>
  rpt gen_tac >> disch_tac >>
  Cases_on `?ty body. t = CL_Expr_lam ty body` >> fs []
  >- (fs [CL_betaPeel_lam_CheckM, CL_betaPeelLam_CheckM_def,
          CL_betaPeel_nil_CheckM] >>
      qexists_tac `FF + 1` >>
      qexists_tac `CL_Expr_lam (CL_Expr_instantiateList ty acc 0)
                              (CL_Expr_instantiateList body acc 1)` >>
      simp [CL_betaPeel_nil_CheckM, CL_instList_lam, CL_whnfCore_lam,
            CL_appStep_CheckM_def, GSYM CL_instList_cons0] >>
      irule CL_whnfCore_mono >> qexists_tac `FF` >> simp [])
  >- (fs [CL_betaPeel_ne_lam_CheckM] >>
      `CL_Expr_mkAppN (CL_Expr_instantiateList t acc 0) [a] =
       CL_Expr_app (CL_Expr_instantiateList t acc 0) a` by
        (qspecl_then [`CL_Expr_instantiateList t acc 0`, `[]`, `a`] mp_tac
           CL_Expr_mkAppN_append_one >> simp [CL_Expr_mkAppN_def]) >>
      fs [] >> drule CL_whnfCore_app_split >> strip_tac >>
      qexistsl_tac [`G`, `w`] >> simp [CL_betaPeel_nil_CheckM])
  >- (fs [CL_betaPeel_lam_CheckM, CL_betaPeelLam_CheckM_def] >>
      first_x_assum (drule_then strip_assume_tac) >>
      qexistsl_tac [`F'`, `w`] >>
      simp [CL_betaPeel_lam_CheckM, CL_betaPeelLam_CheckM_def])
  >- (fs [CL_betaPeel_ne_lam_CheckM] >>
      qspecl_then [`CL_Expr_instantiateList t acc 0`, `h :: xs`, `a`]
        (assume_tac o SIMP_RULE (srw_ss()) [APPEND]) CL_Expr_mkAppN_append_one >>
      fs [] >>
      drule CL_whnfCore_app_split >> strip_tac >>
      qexistsl_tac [`G`, `w`] >> simp [CL_betaPeel_ne_lam_CheckM])
QED
