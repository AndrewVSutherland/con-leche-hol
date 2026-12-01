Theory CL3_Model_Inductives_PosDerivMono_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CL_Verify_InferLemmas_1
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Verify_Denote_Lemmas_1 CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CL_Verify_Denote_1 CLT_Verify_Denote CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_PosDerivMono_1
  CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4
  CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7
  CL3_Model_Inductives_PosDerivMono_8 CL3_Model_Inductives_PosDerivMono_9 CL3_Model_Inductives_PosDerivMono_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.resultIdxConst_of_resultAt  Model_Inductives_PosDerivMono.lean:822 *)
Theorem CL_Model_resultIdxConst_of_resultAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (D:num) (res:CL_Expr).
          CL_NestCtx_hiAt ctx 0 <= D ==>
          CL_nestResHead res ==>
          EVERY (\(a:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) a)
            (CL_Expr_getAppArgs res) ==>
          (!(R:(num -> 'V) -> (num -> 'V) -> bool) (r:CL_Term_Term).
             CL_Model_ResultAt L env m phi ctx.nP (CL_NestCtx_hiAt ctx 0) D res R r ==>
             CL_Model_ResultIdxConst L R r)))
Proof
  simp [CL_Model_ResultAt_def, CL_Model_ResultIdxConst_def, EVERY_MEM] >>
  rpt strip_tac >>
  `CL_Verify_denote m env phi D
      (CL_Expr_mkAppN (CL_Expr_getAppFn res) (CL_Expr_getAppArgs res)) = SOME r`
    by simp [CL_Expr_mkAppN_getApp] >>
  drule CL_Verify_denote_mkAppN_inv >> rpt strip_tac >>
  `!a. MEM a (CL_Expr_getAppArgs res) ==> CL_Expr_WScoped D a`
    by (mp_tac (Q.SPECL [`D`, `CL_Expr_getAppArgs res`, `CL_Expr_getAppFn res`]
           CL_Model_wScoped_mkAppN) >> simp [CL_Expr_mkAppN_getApp]) >>
  `?j ty. CL_Expr_getAppFn res = CL_Expr_fvar j ty`
    by (fs [CL_nestResHead_def] >> Cases_on `CL_Expr_getAppFn res` >> fs []) >>
  fs [CL_Verify_denote_fvar] >>
  qexistsl_tac [`D - 1 - j`, `vs`] >> simp [] >>
  drule CL_Model_constOn_spine >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`phi`, `ctx.names`, `ctx.nP`,
                          `CL_NestCtx_hiAt ctx 0`, `D`, `R`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_Expr_getAppArgs res`, `vs`] mp_tac) >>
  simp []
QED
