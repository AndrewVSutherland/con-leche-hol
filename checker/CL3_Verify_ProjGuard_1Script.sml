Theory CL3_Verify_ProjGuard_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Shift_1 CLT_Kernel_Env
  CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_Denote_IndFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.GuardRowsWS  Verify_ProjGuard.lean:28 *)
Definition CL_GuardRowsWS_def:
  (CL_GuardRowsWS : (num # CL_Expr) list -> bool) (rows:(num # CL_Expr) list) <=>
    !(p:num # CL_Expr). MEM p rows ==> CL_Expr_WScoped (FST p) (SND p)
End

(* Lean: ConLeche.GuardRowsWS.head  Verify_ProjGuard.lean:34 *)
Theorem CL_GuardRowsWS_head:
  !(d:num) (dom:CL_Expr) (rest:(num # CL_Expr) list).
    CL_GuardRowsWS ((d, dom) :: rest) ==> CL_Expr_WScoped d dom
Proof
  simp [CL_GuardRowsWS_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* Lean: ConLeche.GuardRowsWS.tail  Verify_ProjGuard.lean:38 *)
Theorem CL_GuardRowsWS_tail:
  !(p:num # CL_Expr) (rest:(num # CL_Expr) list). CL_GuardRowsWS (p :: rest) ==> CL_GuardRowsWS rest
Proof
  simp [CL_GuardRowsWS_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* Lean: ConLeche.projGuardRowsGo_ws  Verify_ProjGuard.lean:42 *)
Theorem CL_projGuardRowsGo_ws:
  !(k:num) (d:num) (r:CL_Expr) (rows:(num # CL_Expr) list).
    CL_Expr_WScoped d r ==> CL_projGuardRowsGo k d r = SOME rows ==> CL_GuardRowsWS rows
Proof
  Induct_on `k`
  >- (rpt gen_tac >> Cases_on `r` >>
      rw [CL_projGuardRowsGo_def, CL_Expr_WScoped_def, CL_GuardRowsWS_def] >>
      gvs []) >>
  rpt gen_tac >> Cases_on `r` >>
  simp [CL_projGuardRowsGo_def, CL_Expr_WScoped_def] >>
  disch_tac >> IF_CASES_TAC >> simp []
  >- (BasicProvers.TOP_CASE_TAC >> simp [] >> strip_tac >>
      rename1 `CL_projGuardRowsGo k (d + 1)
        (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) = SOME rest` >>
      `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)` by
        (fs [] >> irule CL_Expr_WScoped_instantiate1 >> fs []) >>
      `CL_GuardRowsWS rest` by metis_tac [] >>
      gvs [CL_GuardRowsWS_def, DISJ_IMP_THM, FORALL_AND_THM])
  >- (strip_tac >> rename1 `CL_projGuardRowsGo k (d + 1) body = SOME rows` >>
      `CL_Expr_WScoped (d + 1) body` by
        (irule CL_Expr_WScoped_mono >> qexists_tac `d` >> fs []) >>
      metis_tac [])
QED

(* Lean: ConLeche.projGuardRows_ws  Verify_ProjGuard.lean:78 *)
Theorem CL_projGuardRows_ws:
  !(findQ:CL_Name -> CL_ConstantInfo option) (entry:CL_ProjEntry) (us:CL_Level list) (rows:(num # CL_Expr) list).
    (!(ci:CL_ConstantInfo).
       findQ entry.ctor = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type) ==>
    CL_projGuardRows findQ entry us = SOME rows ==>
    CL_GuardRowsWS rows
Proof
  rpt gen_tac >> disch_tac >> simp [CL_projGuardRows_def] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  rename1 `findQ entry.ctor = SOME ci` >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  rename1 `_ = SOME opened` >> PairCases_on `opened` >> simp [] >>
  strip_tac >>
  `CL_Expr_WScoped 0 (CL_Expr_instantiateLevelParams
      (CL_ConstantInfo_toConstantVal ci).levelParams us
      (CL_ConstantInfo_toConstantVal ci).type)` by
    (irule CL_Expr_WScoped_of_not_hasFvar >>
     simp [CL_Expr_hasFvar_instantiateLevelParams] >> metis_tac []) >>
  `CL_Expr_WScoped entry.numParams opened1` by
    (drule CL_openPisAtFvars_WScoped >> fs []) >>
  metis_tac [CL_projGuardRowsGo_ws]
QED
