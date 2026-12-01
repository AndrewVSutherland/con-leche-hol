Theory CL3_Verify_Cached_KnotCongr_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Cached_ExprOpsC
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT3_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.FEnv.rawTable?_push  Verify_Cached_KnotCongr.lean:53 *)
Theorem CL_Cached_FEnv_rawTableQ_push:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(ci:CL_ConstantInfo). CL_FEnv_rawTableQ (CL_FEnv_push fe ci) = CL_FEnv_rawTableQ fe)
Proof
  rw [FUN_EQ_THM, CL_FEnv_rawTableQ_def, CL_FEnv_push_def, LET_THM]
QED

(* Lean: ConLeche.Cached.FEnv.rawTable?_pushAll  Verify_Cached_KnotCongr.lean:56 *)
Theorem CL_Cached_FEnv_rawTableQ_pushAll:
  !(L:CL_ConstantInfo list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==> CL_FEnv_rawTableQ (CL_FEnv_pushAll L fe) = CL_FEnv_rawTableQ fe
Proof
  Induct_on `L` >> rw [CL_FEnv_pushAll_def] >>
  metis_tac [CL_FEnv_ok_push, CL_Cached_FEnv_rawTableQ_push]
QED

(* Lean: ConLeche.Cached.findProj?_congr  Verify_Cached_KnotCongr.lean:63 *)
Theorem CL_Cached_findProjQ_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_FEnv_findProjQ fe1 = CL_FEnv_findProjQ fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_FEnv_findProjQ_def]
QED

(* Lean: ConLeche.Cached.andRescueSlotsF_congr  Verify_Cached_KnotCongr.lean:69 *)
Theorem CL_Cached_andRescueSlotsF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_FEnv_andRescueSlotsF fe1 = CL_FEnv_andRescueSlotsF fe2)
Proof
  rpt strip_tac >>
  `CL_FEnv_findProjQ fe1 = CL_FEnv_findProjQ fe2` by metis_tac [CL_Cached_findProjQ_congr] >>
  simp [FUN_EQ_THM] >> simp [CL_FEnv_andRescueSlotsF_def]
QED

(* Lean: ConLeche.Cached.headHintC_congr  Verify_Cached_KnotCongr.lean:80 *)
Theorem CL_Cached_headHintC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_headHintC fe1 = CL_Cached_headHintC fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_headHintC_def]
QED

(* Lean: ConLeche.Cached.unfoldableHeadC_congr  Verify_Cached_KnotCongr.lean:85 *)
Theorem CL_Cached_unfoldableHeadC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_unfoldableHeadC fe1 = CL_Cached_unfoldableHeadC fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_unfoldableHeadC_def]
QED

(* Lean: ConLeche.Cached.etaCtorShapeC_congr  Verify_Cached_KnotCongr.lean:90 *)
Theorem CL_Cached_etaCtorShapeC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_etaCtorShapeC fe1 = CL_Cached_etaCtorShapeC fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_etaCtorShapeC_def]
QED

(* Lean: ConLeche.Cached.ctorTargetC_congr  Verify_Cached_KnotCongr.lean:95 *)
Theorem CL_Cached_ctorTargetC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_ctorTargetC fe1 = CL_Cached_ctorTargetC fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_ctorTargetC_def]
QED

(* Lean: ConLeche.Cached.ctorTargetForC_congr  Verify_Cached_KnotCongr.lean:100 *)
Theorem CL_Cached_ctorTargetForC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_ctorTargetForC fe1 = CL_Cached_ctorTargetForC fe2)
Proof
  rpt strip_tac >>
  `CL_Cached_ctorTargetC fe1 = CL_Cached_ctorTargetC fe2` by metis_tac [CL_Cached_ctorTargetC_congr] >>
  simp [FUN_EQ_THM] >> simp [CL_Cached_ctorTargetForC_def]
QED

(* Lean: ConLeche.Cached.ctorHeadAgainstC_congr  Verify_Cached_KnotCongr.lean:105 *)
Theorem CL_Cached_ctorHeadAgainstC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_ctorHeadAgainstC fe1 = CL_Cached_ctorHeadAgainstC fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_ctorHeadAgainstC_def]
QED

(* Lean: ConLeche.Cached.constTyAtM_congr  Verify_Cached_KnotCongr.lean:110 *)
Theorem CL_Cached_constTyAtM_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_constTyAtM fe1 = CL_Cached_constTyAtM fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_constTyAtM_def]
QED

(* Lean: ConLeche.Cached.constValAtM_congr  Verify_Cached_KnotCongr.lean:115 *)
Theorem CL_Cached_constValAtM_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_constValAtM fe1 = CL_Cached_constValAtM fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_constValAtM_def]
QED

(* Lean: ConLeche.Cached.ruleBodyAtM_congr  Verify_Cached_KnotCongr.lean:120 *)
Theorem CL_Cached_ruleBodyAtM_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_ruleBodyAtM fe1 = CL_Cached_ruleBodyAtM fe2)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >>
  simp [CL_Cached_ruleBodyAtM_def]
QED

(* Lean: ConLeche.Cached.unfoldDefinitionI_congr  Verify_Cached_KnotCongr.lean:163 *)
Theorem CL_Cached_unfoldDefinitionI_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_unfoldDefinitionI fe1 = CL_Cached_unfoldDefinitionI fe2)
Proof
  rpt strip_tac >>
  `CL_Cached_constValAtM fe1 = CL_Cached_constValAtM fe2` by metis_tac [CL_Cached_constValAtM_congr] >>
  simp [FUN_EQ_THM] >> simp [CL_Cached_unfoldDefinitionI_def]
QED
