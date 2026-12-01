Theory CL3_Model_Inductives_GenRecRules_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CLT_Term_Syntax CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Reading_LpDefF_1 CL3_Model_Reading_LpDefF_2
  CL3_Model_Inductives_TargetResidue_1 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lpDefF_getAppArgs  Model_Inductives_GenRecRules.lean:570 *)
Theorem CL_Model_lpDefF_getAppArgs:
  !(ps:CL_Name list) (e:CL_Expr).
    CL_Model_lpDefF ps e ==> (!(a:CL_Expr). MEM a (CL_Expr_getAppArgs e) ==> CL_Model_lpDefF ps a)
Proof
  rpt strip_tac
  >> qspecl_then [‘ps’, ‘CL_Expr_getAppArgs e’, ‘CL_Expr_getAppFn e’] mp_tac CL_Model_lpDefF_mkAppN_args
  >> simp [CL_Expr_mkAppN_getApp]
QED

(* Lean: ConLeche.Model.openLamsM_lp  Model_Inductives_GenRecRules.lean:574 *)
Theorem CL_Model_openLamsM_lp:
  !(ps:CL_Name list) (n:num) (e:CL_Expr) (j:num) (bs:CL_Expr list) (r:CL_Expr).
    CL_Model_openLamsM n e j = SOME (bs, r) ==>
    CL_Model_lpDefF ps e ==>
    (!(b:CL_Expr). MEM b bs ==> CL_Model_lpDefF ps b) /\ CL_Model_lpDefF ps r
Proof
  gen_tac >> Induct_on ‘n’
  >- (simp [CL_Model_openLamsM_def])
  >> Cases_on ‘e’ >> simp [CL_Model_openLamsM_def]
  >> rpt gen_tac >> strip_tac >> strip_tac
  >> gvs [CL_Model_lpDefF_def]
  >> PairCases_on ‘oo’
  >> first_x_assum drule
  >> impl_tac
  >- (irule CL_Model_lpDefF_instantiate1 >> simp [CL_Model_lpDefF_def])
  >> strip_tac >> rw [] >> gvs []
QED

(* Lean: ConLeche.Model.readLamBs_params  Model_Inductives_GenRecRules.lean:605 *)
Theorem CL_Model_readLamBs_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ps:CL_Name list) (psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(q:CL_Name). MEM q ps ==> psi1 q = psi2 q) ==>
          (!(j:num) (bs:CL_Expr list).
             (!(b:CL_Expr). MEM b bs ==> CL_Model_lpDefF ps b) ==>
             CL_Model_readLamBs m env psi1 j bs = CL_Model_readLamBs m env psi2 j bs)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >> Induct_on ‘bs’ >> simp [CL_Model_readLamBs_def]
  >> rpt strip_tac
  >> AP_THM_TAC >> AP_TERM_TAC
  >> irule CL_Model_denote_params_extF
  >> simp [] >> metis_tac []
QED
