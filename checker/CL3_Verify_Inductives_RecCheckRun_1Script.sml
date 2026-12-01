Theory CL3_Verify_Inductives_RecCheckRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Basis_Names CLT_Kernel_ExprOps
  CLT3_Kernel_FEnv CLT3_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT3_Kernel_Core CL_Kernel_Expr_2
  CL_Kernel_Name_1 CL_Kernel_Expr_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_ExceptBind_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.TargetMajorRun  Verify_Inductives_RecCheckRun.lean:40 *)
Inductive CL_TargetMajorRun:
[CL_TargetMajorRun_member:]
  (!(II:CL_Name) (t:num) (ms:CL_MemberShape) (nfs:CL_NestCtorNf list).
     CL_Expr_getAppFn mty = CL_Expr_const II (MAP CL_Level_param (CL_BlockShape_lps p)) /\
     CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p) = SOME t /\
     oEL t p.members = SOME ms /\
     TAKE p.nP (CL_Expr_getAppArgs mty) = TAKE p.nP fvs ==>
     CL_TargetMajorRun ops fe p pfvs fvs mty
       (<| ind := II ; lvls := MAP CL_Level_param (CL_BlockShape_lps p) ; ds := TAKE p.nP fvs ; nPc := p.nP ;
           nIdx := ms.nIdx ; ctors := ms.ctors ; member := SOME t ; nfs := nfs ; pfvs := pfvs |> : CL_TargetMajor))
[CL_TargetMajorRun_outside:]
  (!(II:CL_Name) (us:CL_Level list) (nPc:num) (nIdx:num) (ctors:(CL_ConstantVal # num) list) (sI:CL_Level) (nfs:CL_NestCtorNf list).
     CL_Expr_getAppFn mty = CL_Expr_const II us /\
     CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p) = NONE /\
     II <> CL_quotName /\
     CL_targetCtorsOf fe II = SOME (nPc, ctors) /\
     LENGTH (TAKE nPc (CL_Expr_getAppArgs mty)) = nPc /\
     (!x. MEM x (TAKE nPc (CL_Expr_getAppArgs mty)) ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) /\
     EXISTS (\x. CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 x) (TAKE nPc (CL_Expr_getAppArgs mty)) /\
     CL_targetOutsideInst_CheckM ops fe II us (TAKE nPc (CL_Expr_getAppArgs mty)) = CL_Except_ok (nIdx, sI) /\
     CL_Level_isEquiv sI p.resSort = SOME T ==>
     CL_TargetMajorRun ops fe p pfvs fvs mty
       (<| ind := II ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs mty) ; nPc := nPc ; nIdx := nIdx ;
           ctors := ctors ; member := NONE ; nfs := nfs ; pfvs := pfvs |> : CL_TargetMajor))
End

(* Lean: ConLeche.TargetMajorRun.outside_facts  Verify_Inductives_RecCheckRun.lean:75 *)
Theorem CL_TargetMajorRun_outside_facts:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
    CL_TargetMajorRun ops fe p pfvs fvs mty M ==>
    M.member = NONE ==>
    (?(sI:CL_Level).
       CL_Expr_getAppFn mty = CL_Expr_const M.ind M.lvls /\
       CL_List_findIdxQ (\x. x = M.ind) (CL_BlockShape_memberNames p) = NONE /\
       M.ind <> CL_quotName /\
       CL_targetCtorsOf fe M.ind = SOME (M.nPc, M.ctors) /\
       M.ds = TAKE M.nPc (CL_Expr_getAppArgs mty) /\
       LENGTH M.ds = M.nPc /\
       (!x. MEM x M.ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) /\
       CL_targetOutsideInst_CheckM ops fe M.ind M.lvls M.ds = CL_Except_ok (M.nIdx, sI) /\
       CL_Level_isEquiv sI p.resSort = SOME T)
Proof
  simp [Once CL_TargetMajorRun_cases] >>
  rpt strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.TargetMajorRun.member_facts  Verify_Inductives_RecCheckRun.lean:98 *)
Theorem CL_TargetMajorRun_member_facts:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor) (t:num).
    CL_TargetMajorRun ops fe p pfvs fvs mty M ==>
    M.member = SOME t ==>
    oEL t (CL_BlockShape_memberCtors p) = SOME M.ctors /\ M.nPc = p.nP
Proof
  simp [Once CL_TargetMajorRun_cases] >>
  rpt strip_tac >> gvs [CL_BlockShape_memberCtors_def, oEL_EQ_EL, EL_MAP]
QED

(* Lean: ConLeche.targetMajorOf_run  Verify_Inductives_RecCheckRun.lean:113 *)
Theorem CL_targetMajorOf_run:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
    CL_targetMajorOf_CheckM ops fe p pfvs fvs mty = CL_Except_ok M ==>
    CL_TargetMajorRun ops fe p pfvs fvs mty M /\ M.pfvs = pfvs
Proof
  rpt gen_tac >>
  Cases_on `CL_Expr_getAppFn mty` >>
  fs [CL_targetMajorOf_CheckM_def] >>
  rename1 `CL_Expr_getAppFn mty = CL_Expr_const II us` >>
  Cases_on `CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p)` >>
  fs [CL_Except_bind_simps]
  >- (Cases_on `II = CL_quotName` >> fs [CL_Except_bind_simps] >>
      Cases_on `CL_targetCtorsOf fe II` >> fs [] >>
      rename1 `CL_targetCtorsOf fe II = SOME cs` >>
      PairCases_on `cs` >> fs [] >>
      rename1 `CL_targetCtorsOf fe II = SOME (nPc, ctors)` >>
      IF_CASES_TAC >> fs [CL_Except_bind_simps] >>
      IF_CASES_TAC >> fs [CL_Except_bind_simps] >>
      Cases_on `CL_targetOutsideInst_CheckM ops fe II us
                    (TAKE nPc (CL_Expr_getAppArgs mty))` >>
      fs [CL_Except_bind_simps] >>
      rename1 `CL_targetOutsideInst_CheckM ops fe II us _ = CL_Except_ok inst` >>
      PairCases_on `inst` >> fs [] >>
      rename1 `CL_targetOutsideInst_CheckM ops fe II us _ = CL_Except_ok (nIdx, sI)` >>
      Cases_on `CL_Level_isEquiv sI p.resSort` >>
      fs [CL_liftFueled_CheckM_def, CL_Except_bind_simps] >>
      rename1 `CL_Level_isEquiv sI p.resSort = SOME bq` >>
      Cases_on `bq` >> fs [CL_Except_bind_simps] >>
      strip_tac >> gvs [EVERY_MEM] >>
      irule CL_TargetMajorRun_outside >> metis_tac [])
  >- (rename1 `CL_List_findIdxQ _ (CL_BlockShape_memberNames p) = SOME t` >>
      Cases_on `oEL t p.members` >>
      fs [CL_unwrapOr_CheckM_def, CL_Except_bind_simps] >>
      IF_CASES_TAC >> fs [CL_Except_bind_simps] >>
      strip_tac >> gvs [] >>
      irule CL_TargetMajorRun_member >> simp [])
QED
