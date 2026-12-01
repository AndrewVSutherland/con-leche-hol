Theory CL3_Verify_Cached_BlockOverlay_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_BlockOverlay_1 CL3_Verify_Cached_BlockOverlay_2 CL3_Verify_Cached_BlockOverlay_3
  CL3_Verify_Cached_BlockOverlay_4 CL3_Verify_Cached_BlockOverlay_5 CL3_Verify_Cached_BlockOverlay_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.classRuleOk_congrR *)
Theorem CL_Cached_classRuleOk_congrR_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(feT:CL_FEnv).
       CL_FEnv_ok feT ==>
       (!(feR1:CL_FEnv).
          CL_FEnv_ok feR1 ==>
          (!(feR2:CL_FEnv).
             CL_FEnv_ok feR2 ==>
             CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
             feR1.env = feR2.env ==>
             (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr).
                CL_classRuleOk_FueledM ops feT feR1 cvR n gen =
                  CL_classRuleOk_FueledM ops feT feR2 cvR n gen))))
Proof
  rpt strip_tac >>
  simp [CL_classRuleOk_FueledM_def, CL_classRuleCheck_FueledM_def]
QED

(* Aux: added instances of ConLeche.Cached.classRulesOk_congrR *)
Theorem CL_Cached_classRulesOk_congrR_FueledM:
  !(ops:CL_CheckerOps_FueledM).
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.inferType a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr) (a3:CL_Expr). CL_FueledM_ok (ops.isDefEq a0 a1 a2 a3)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.ensureSort a0 a1 a2)) /\
    (!(a0:CL_Env) (a1:num) (a2:CL_Expr). CL_FueledM_ok (ops.whnf a0 a1 a2)) ==>
    (!(feT:CL_FEnv).
       CL_FEnv_ok feT ==>
       (!(feR1:CL_FEnv).
          CL_FEnv_ok feR1 ==>
          (!(feR2:CL_FEnv).
             CL_FEnv_ok feR2 ==>
             CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
             feR1.env = feR2.env ==>
             (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (xs:CL_ClassCtor list).
                CL_classRulesOk_FueledM ops feT feR1 g recOf cvR c xs =
                  CL_classRulesOk_FueledM ops feT feR2 g recOf cvR c xs))))
Proof
  rpt strip_tac >>
  `!n gen. CL_classRuleOk_FueledM ops feT feR1 cvR n gen =
           CL_classRuleOk_FueledM ops feT feR2 cvR n gen` by
    (rpt gen_tac >> irule CL_Cached_classRuleOk_congrR_FueledM >> simp []) >>
  Induct_on `xs` >> simp [CL_classRulesOk_FueledM_def]
QED
