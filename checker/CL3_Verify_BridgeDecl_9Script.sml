Theory CL3_Verify_BridgeDecl_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_CoreDefs
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase CLT_Kernel_Level
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_BlockShape CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality eval_fueled_if:
  (if b then (f:num -> 'a) else g) n = (if b then f n else g n)
Proof
  Cases_on `b` >> simp []
QED

Triviality eval_fueled_unwrap:
  CL_unwrapOr_FueledM x e n = CL_unwrapOr_CheckM x e
Proof
  Cases_on `x` >>
  simp [CL_unwrapOr_FueledM_def, CL_unwrapOr_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.classConstOk_datF  Verify_BridgeDecl.lean:785 *)
Theorem CL_classConstOk_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (FF:num).
       CL_classConstOk_FueledM (CL_fueledOpsM mode) fe cv FF =
         CL_classConstOk_CheckM (CL_fueledOps mode FF) fe cv)
Proof
  rpt strip_tac >>
  simp [CL_classConstOk_FueledM_def, CL_classConstOk_CheckM_def,
        LET_THM, eval_fueled_if, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def, CL_Except_bind_simps,
        CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.classRecTyCheck_datF  Verify_BridgeDecl.lean:790 *)
Theorem CL_classRecTyCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cvRi:CL_ConstantVal) (cvG:CL_ConstantVal) (FF:num).
       CL_classRecTyCheck_FueledM (CL_fueledOpsM mode) fe cvRi cvG FF =
         CL_classRecTyCheck_CheckM (CL_fueledOps mode FF) fe cvRi cvG)
Proof
  rpt strip_tac >>
  simp [CL_classRecTyCheck_FueledM_def, CL_classRecTyCheck_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        eval_fueled_if, CL_classConstOk_datF, CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.classRecTyOk_datF  Verify_BridgeDecl.lean:797 *)
Theorem CL_classRecTyOk_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (c:num) (FF:num).
       CL_classRecTyOk_FueledM (CL_fueledOpsM mode) fe g k rc cvRi c FF =
         CL_classRecTyOk_CheckM (CL_fueledOps mode FF) fe g k rc cvRi c)
Proof
  rpt strip_tac >>
  simp [CL_classRecTyOk_FueledM_def, CL_classRecTyOk_CheckM_def,
        LET_THM, eval_fueled_if, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def, CL_Except_bind_simps, eval_fueled_unwrap,
        CL_classRecTyCheck_datF]
QED

(* Lean: ConLeche.classRecTysOk_datF  Verify_BridgeDecl.lean:805 *)
Theorem CL_classRecTysOk_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (FF:num) (recs:CL_RecShape list) (cvs:CL_ConstantVal list) (cls:num list).
       CL_classRecTysOk_FueledM (CL_fueledOpsM mode) fe g k recs cvs cls FF =
         CL_classRecTysOk_CheckM (CL_fueledOps mode FF) fe g k recs cvs cls)
Proof
  rpt strip_tac >>
  qid_spec_tac `cls` >> qid_spec_tac `cvs` >>
  Induct_on `recs` >-
    simp [CL_classRecTysOk_FueledM_def, CL_classRecTysOk_CheckM_def,
          CL_FueledM_pure_def] >>
  rpt gen_tac >> Cases_on `cvs` >> Cases_on `cls` >>
  simp [CL_classRecTysOk_FueledM_def, CL_classRecTysOk_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_classRecTyOk_datF]
QED

(* Lean: ConLeche.classRuleCheck_datF  Verify_BridgeDecl.lean:817 *)
Theorem CL_classRuleCheck_datF:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr) (FF:num).
          CL_classRuleCheck_FueledM (CL_fueledOpsM mode) feT feR cvR n gen FF =
            CL_classRuleCheck_CheckM (CL_fueledOps mode FF) feT feR cvR n gen))
Proof
  rpt strip_tac >>
  simp [CL_classRuleCheck_FueledM_def, CL_classRuleCheck_CheckM_def,
        LET_THM, eval_fueled_if, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def, CL_Except_bind_simps, eval_fueled_unwrap,
        UNCURRY, CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.classRuleOk_datF  Verify_BridgeDecl.lean:825 *)
Theorem CL_classRuleOk_datF:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr) (FF:num).
          CL_classRuleOk_FueledM (CL_fueledOpsM mode) feT feR cvR n gen FF =
            CL_classRuleOk_CheckM (CL_fueledOps mode FF) feT feR cvR n gen))
Proof
  rpt strip_tac >>
  simp [CL_classRuleOk_FueledM_def, CL_classRuleOk_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_classRuleCheck_datF]
QED

(* Lean: ConLeche.classRulesOk_datF  Verify_BridgeDecl.lean:832 *)
Theorem CL_classRulesOk_datF:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (FF:num) (xs:CL_ClassCtor list).
          CL_classRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cvR c xs FF =
            CL_classRulesOk_CheckM (CL_fueledOps mode FF) feT feR g recOf cvR c xs))
Proof
  rpt strip_tac >> Induct_on `xs` >>
  simp [CL_classRulesOk_FueledM_def, CL_classRulesOk_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, eval_fueled_unwrap,
        CL_classRuleOk_datF]
QED

(* Lean: ConLeche.classRecsRulesOk_datF  Verify_BridgeDecl.lean:843 *)
Theorem CL_classRecsRulesOk_datF:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (FF:num) (cvs:CL_ConstantVal list) (cs:num list).
          CL_classRecsRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cvs cs FF =
            CL_classRecsRulesOk_CheckM (CL_fueledOps mode FF) feT feR g recOf cvs cs))
Proof
  rpt strip_tac >> qid_spec_tac `cs` >> Induct_on `cvs` >-
    simp [CL_classRecsRulesOk_FueledM_def, CL_classRecsRulesOk_CheckM_def,
          CL_FueledM_pure_def] >>
  rpt gen_tac >> Cases_on `cs` >>
  simp [CL_classRecsRulesOk_FueledM_def, CL_classRecsRulesOk_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_classRulesOk_datF]
QED

Triviality eval_fueled_checkConstantValF:
  CL_checkConstantValF_FueledM (CL_fueledOpsM mode) fe cv a b c n =
  CL_checkConstantValF_CheckM (CL_fueledOps mode n) fe cv a b c
Proof
  simp [CL_checkConstantValF_FueledM_def, CL_checkConstantValF_CheckM_def,
        LET_THM, eval_fueled_if, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def, CL_Except_bind_simps,
        CL_fueledOpsM_def, CL_fueledOps_def]
QED

(* Lean: ConLeche.classStreamRecs_datF  Verify_BridgeDecl.lean:855 *)
Theorem CL_classStreamRecs_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(FF:num) (recs:CL_RecShape list).
       CL_classStreamRecs_FueledM (CL_fueledOpsM mode) fe recs FF =
         CL_classStreamRecs_CheckM (CL_fueledOps mode FF) fe recs)
Proof
  rpt strip_tac >> Induct_on `recs` >>
  simp [CL_classStreamRecs_FueledM_def, CL_classStreamRecs_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, eval_fueled_checkConstantValF]
QED
