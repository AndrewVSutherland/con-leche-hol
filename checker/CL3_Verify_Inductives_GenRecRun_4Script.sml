Theory CL3_Verify_Inductives_GenRecRun_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase CLT_Kernel_Env CLT_Kernel_Level CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_ExceptBind_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem unwrapOr_CheckM_ok_iff[local]:
  CL_unwrapOr_CheckM x e = CL_Except_ok a <=> x = SOME a
Proof
  Cases_on `x` >> simp [CL_unwrapOr_CheckM_def]
QED

(* Lean: ConLeche.classRuleOk_run  Verify_Inductives_GenRecRun.lean:582 *)
Theorem CL_classRuleOk_run:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr) (out:CL_Expr) (FF:num).
          CL_classRuleOk_CheckM (CL_fueledOps mode FF) feT feR cvR n gen = CL_Except_ok out ==>
          (?(x:CL_Expr list # CL_Expr # CL_Expr).
             CL_ClassRuleRun mode FF feT feR cvR n gen out (FST x) (FST (SND x)) (SND (SND x)) /\ T)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_classRuleOk_CheckM_def, CL_Except_bind_ok] >> strip_tac >>
  gvs [CL_classRuleCheck_CheckM_def, CL_Except_bind_simps] >>
  Cases_on `CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen` >> gvs [] >>
  Cases_on `CL_Expr_allLevelParamsDefined cvR.levelParams gen` >> gvs [] >>
  Cases_on `CL_Expr_constsResolveF feR gen` >> gvs [CL_Except_bind_ok] >>
  gvs [unwrapOr_CheckM_ok_iff] >>
  rename1 `CL_Expr_stripLams n gen = SOME p` >> PairCases_on `p` >>
  gvs [AllCaseEqs(), EVERY_MEM] >>
  rename1 `(CL_fueledOps mode FF).inferType feR.env 0 gen = CL_Except_ok tyR` >>
  qexists_tac `(p0,p1,tyR)` >> simp [CL_ClassRuleRun_def]
QED

(* Lean: ConLeche.classRulesOk_run  Verify_Inductives_GenRecRun.lean:613 *)
Theorem CL_classRulesOk_run:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (FF:num) (xs:CL_ClassCtor list) (rhss:CL_Expr list).
          CL_classRulesOk_CheckM (CL_fueledOps mode FF) feT feR g recOf cvR c xs = CL_Except_ok rhss ==>
          LENGTH rhss = LENGTH xs /\
          (!(j:num) (x:CL_ClassCtor).
             oEL j xs = SOME x ==>
             (?(gen:CL_Expr) (rhs:CL_Expr).
                oEL j rhss = SOME rhs /\
                CL_classGenRule g recOf (MAP CL_Level_param cvR.levelParams) c x = SOME gen /\
                (?(x1:CL_Expr list # CL_Expr # CL_Expr).
                   CL_ClassRuleRun mode FF feT feR cvR (g.nP + LENGTH g.slots + x.nF) gen rhs (FST x1)
                     (FST (SND x1))
                     (SND (SND x1)) /\
                   T)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `rhss` >> Induct_on `xs` >-
    simp [CL_classRulesOk_CheckM_def, oEL_def] >>
  simp [CL_classRulesOk_CheckM_def, CL_Except_bind_ok] >> rpt gen_tac >> strip_tac >>
  gvs [unwrapOr_CheckM_ok_iff] >>
  gen_tac >> Cases_on `j` >> simp [oEL_def] >>
  metis_tac [CL_classRuleOk_run]
QED
