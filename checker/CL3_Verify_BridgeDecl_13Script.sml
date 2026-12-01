Theory CL3_Verify_BridgeDecl_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env
  CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Kernel_FEnv
  CLT_Kernel_Level CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_StreamRecs CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.recDomsAt_datF  Verify_BridgeDecl.lean:901 *)
Theorem CL_recDomsAt_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_Name) (sfvs:CL_Expr list) (gfvs:CL_Expr list) (FF:num) (j:num) (k:num).
    CL_recDomsAt_FueledM (CL_fueledOpsM mode) env rec sfvs gfvs j k FF =
      CL_recDomsAt_CheckM (CL_fueledOps mode FF) env rec sfvs gfvs j k
Proof
  rpt gen_tac >> qid_spec_tac `j` >> Induct_on `k` >>
  simp [CL_recDomsAt_CheckM_def, CL_recDomsAt_FueledM_def, CL_FueledM_pure_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_unwrapOr_atF, CL_fueledOpsM_isDefEq_atF]
QED

(* Lean: ConLeche.recTyOpened_datF  Verify_BridgeDecl.lean:911 *)
Theorem CL_recTyOpened_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_Name) (n:num) (FF:num) (os:(CL_Expr list # CL_Expr) option) (og:(CL_Expr list # CL_Expr) option).
    CL_recTyOpened_FueledM (CL_fueledOpsM mode) env rec n os og FF =
      CL_recTyOpened_CheckM (CL_fueledOps mode FF) env rec n os og
Proof
  rpt gen_tac >> Cases_on `os` >> Cases_on `og` >>
  TRY (rename1 `CL_recTyOpened_FueledM _ _ _ _ (SOME p) (SOME q) _ = _` >>
       PairCases_on `p` >> PairCases_on `q`) >>
  simp [CL_recTyOpened_CheckM_def, CL_recTyOpened_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_recDomsAt_datF, CL_fueledOpsM_isDefEq_atF]
QED

(* Lean: ConLeche.recTyCheck_datF  Verify_BridgeDecl.lean:921 *)
Theorem CL_recTyCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (n:num) (s:CL_Expr) (g:CL_Expr) (FF:num).
       CL_recTyCheck_FueledM (CL_fueledOpsM mode) fe rec lps n s g FF =
         CL_recTyCheck_CheckM (CL_fueledOps mode FF) fe rec lps n s g)
Proof
  rw [] >>
  simp [CL_recTyCheck_CheckM_def, CL_recTyCheck_FueledM_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_fueledOpsM_inferType_atF, CL_fueledOpsM_ensureSort_atF, CL_recTyOpened_datF]
QED

(* Lean: ConLeche.ruleAgree_datF  Verify_BridgeDecl.lean:929 *)
Theorem CL_ruleAgree_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (ctor:CL_Name) (lps:CL_Name list) (s:CL_Expr) (g:CL_Expr) (FF:num).
       CL_ruleAgree_FueledM (CL_fueledOpsM mode) fe rec ctor lps s g FF =
         CL_ruleAgree_CheckM (CL_fueledOps mode FF) fe rec ctor lps s g)
Proof
  rw [] >>
  simp [CL_ruleAgree_CheckM_def, CL_ruleAgree_FueledM_def, CL_FueledM_pure_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_fueledOpsM_inferType_atF, CL_fueledOpsM_isDefEq_atF]
QED

(* Lean: ConLeche.streamRulesShape_datF  Verify_BridgeDecl.lean:937 *)
Theorem CL_streamRulesShape_datF:
  !(rec:CL_Name) (FF:num) (rs:CL_RecRule list) (cs:(CL_ConstantVal # num) list).
    CL_streamRulesShape_FueledM rec rs cs FF = CL_streamRulesShape_CheckM rec rs cs
Proof
  rpt gen_tac >> qid_spec_tac `cs` >> Induct_on `rs` >> Cases_on `cs` >>
  simp [CL_streamRulesShape_CheckM_def, CL_streamRulesShape_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR]
QED

(* Lean: ConLeche.ruleBinds_datF  Verify_BridgeDecl.lean:948 *)
Theorem CL_ruleBinds_datF:
  !(rec:CL_Name) (rP:num) (r:CL_RecRule) (FF:num).
    CL_ruleBinds_FueledM rec rP r FF = CL_ruleBinds_CheckM rec rP r
Proof
  simp [CL_ruleBinds_CheckM_def, CL_ruleBinds_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR]
QED

(* Lean: ConLeche.streamRulesCheck_datF  Verify_BridgeDecl.lean:953 *)
Theorem CL_streamRulesCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (rP:num) (FF:num) (rs:CL_RecRule list) (gs:CL_Expr list).
       CL_streamRulesCheck_FueledM (CL_fueledOpsM mode) fe rec lps rP rs gs FF =
         CL_streamRulesCheck_CheckM (CL_fueledOps mode FF) fe rec lps rP rs gs)
Proof
  rpt strip_tac >> qid_spec_tac `gs` >> Induct_on `rs` >> Cases_on `gs` >>
  simp [CL_streamRulesCheck_CheckM_def, CL_streamRulesCheck_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_ruleAgree_datF, CL_ruleBinds_datF]
QED

(* Lean: ConLeche.streamRecCompare_datF  Verify_BridgeDecl.lean:965 *)
Theorem CL_streamRecCompare_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) (FF:num).
       CL_streamRecCompare_FueledM (CL_fueledOpsM mode) fe rc g FF =
         CL_streamRecCompare_CheckM (CL_fueledOps mode FF) fe rc g)
Proof
  rpt strip_tac >>
  simp [CL_streamRecCompare_CheckM_def, CL_streamRecCompare_FueledM_def,
        CL_FueledM_bind_def, COND_RATOR, CL_recTyCheck_datF, CL_streamRulesCheck_datF]
QED

(* Lean: ConLeche.streamRecCheck_datF  Verify_BridgeDecl.lean:973 *)
Theorem CL_streamRecCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) (FF:num).
       CL_streamRecCheck_FueledM (CL_fueledOpsM mode) fe rc g FF =
         CL_streamRecCheck_CheckM (CL_fueledOps mode FF) fe rc g)
Proof
  rpt strip_tac >>
  simp [CL_streamRecCheck_CheckM_def, CL_streamRecCheck_FueledM_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_streamRulesShape_datF, CL_streamRecCompare_datF]
QED

(* Lean: ConLeche.streamRecsCheck_datF  Verify_BridgeDecl.lean:981 *)
Theorem CL_streamRecsCheck_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(FF:num) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       CL_streamRecsCheck_FueledM (CL_fueledOpsM mode) fe recs out FF =
         CL_streamRecsCheck_CheckM (CL_fueledOps mode FF) fe recs out)
Proof
  rpt strip_tac >> qid_spec_tac `out` >> Induct_on `recs` >> Cases_on `out` >>
  simp [CL_streamRecsCheck_CheckM_def, CL_streamRecsCheck_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def,
        CL_streamRecCheck_datF]
QED

(* Lean: ConLeche.streamKCheck_datF  Verify_BridgeDecl.lean:992 *)
Theorem CL_streamKCheck_datF:
  !(p:CL_BlockShape) (FF:num) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_streamKCheck_FueledM p recs out FF = CL_streamKCheck_CheckM p recs out
Proof
  rpt gen_tac >> qid_spec_tac `out` >> Induct_on `recs` >> Cases_on `out` >>
  simp [CL_streamKCheck_CheckM_def, CL_streamKCheck_FueledM_def,
        CL_FueledM_pure_def, CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR]
QED
