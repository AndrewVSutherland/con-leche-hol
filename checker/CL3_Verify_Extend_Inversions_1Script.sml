Theory CL3_Verify_Extend_Inversions_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs
  CLT3_Kernel_Env CLT3_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error
  CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT3_Kernel_Name CLT_Kernel_Name CL_Kernel_Name_1
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.fueledOps_inferType  Verify_Extend_Inversions.lean:30 *)
Theorem CL_fueledOps_inferType:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (d:num) (e:CL_Expr).
    (CL_fueledOps mode FF).inferType env d e = CL_inferTypeCore mode F env FF d e
Proof
  simp [CL_fueledOps_def]
QED

Theorem cv_except_guard_ok[local]:
  ((if p then m else CL_Except_error e) = CL_Except_ok r <=>
   p /\ m = CL_Except_ok r) /\
  ((if p then CL_Except_error e else m) = CL_Except_ok r <=>
   ~p /\ m = CL_Except_ok r)
Proof
  Cases_on `p` >> simp []
QED

Theorem cv_check_ok[local]:
  !mode FF env cv a b c.
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c = CL_Except_ok () <=>
    CL_Env_findQ env cv.name = NONE /\
    ~(CL_natOpName cv.name /\ ~a) /\
    ~(MEM cv.name CL_reduceOpNames /\ ~b) /\
    ~(CL_sorryAxNameAt cv.name /\ ~c) /\
    CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) /\
    CL_Name_nodup cv.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    (?stype u.
       CL_inferTypeCore mode F env FF 0 cv.type = CL_Except_ok stype /\
       CL_ensureSortCore mode F env FF 0 stype = CL_Except_ok u)
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env cv.name` >>
  simp [CL_checkConstantVal_CheckM_def, CL_fueledOps_def, CL_Except_bind_simps,
        cv_except_guard_ok, CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.checkConstantVal_inv  Verify_Extend_Inversions.lean:39 *)
Theorem CL_checkConstantVal_inv:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c = CL_Except_ok () ==>
    CL_Env_findQ env cv.name = NONE /\
    CL_Name_nodup cv.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    (?(stype:CL_Expr) (u:CL_Level).
       CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
       CL_Expr_constsResolve env cv.type /\
       CL_inferTypeCore mode F env FF 0 cv.type = CL_Except_ok stype /\
       CL_ensureSortCore mode F env FF 0 stype = CL_Except_ok u)
Proof
  simp [cv_check_ok] >> metis_tac []
QED

(* Lean: ConLeche.checkConstantVal_shape  Verify_Extend_Inversions.lean:105 *)
Theorem CL_checkConstantVal_shape:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c = CL_Except_ok () ==>
    CL_litShapeOk (CL_ConstantInfo_axiomInfo cv)
Proof
  simp [cv_check_ok]
QED

(* Lean: ConLeche.checkConstantVal_litShapeAt  Verify_Extend_Inversions.lean:130 *)
Theorem CL_checkConstantVal_litShapeAt:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c = CL_Except_ok () ==> CL_LitShapeAt cv
Proof
  rpt strip_tac >> irule CL_litShapeAt_of_check >>
  drule CL_checkConstantVal_shape >> simp []
QED

(* Lean: ConLeche.checkConstantVal_opName  Verify_Extend_Inversions.lean:134 *)
Theorem CL_checkConstantVal_opName:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv a b c = CL_Except_ok () ==>
    CL_natOpName cv.name ==>
    a
Proof
  simp [cv_check_ok] >> metis_tac []
QED

(* Lean: ConLeche.checkConstantVal_opName_false  Verify_Extend_Inversions.lean:149 *)
Theorem CL_checkConstantVal_opName_false:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (cv:CL_ConstantVal) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cv F b c = CL_Except_ok () ==>
    ~CL_natOpName cv.name
Proof
  metis_tac [CL_checkConstantVal_opName]
QED

(* Lean: ConLeche.installBasisDecl_inv  Verify_Extend_Inversions.lean:157 *)
Theorem CL_installBasisDecl_inv:
  !(env:CL_Env) (env1:CL_Env) (ci:CL_ConstantInfo).
    CL_installBasisDecl_CheckM env ci = CL_Except_ok env1 ==>
    CL_Env_findQ env (CL_ConstantInfo_name ci) = NONE /\
    env1 = <| consts := (ci :: env.consts) ; tables := env.tables |>
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env (CL_ConstantInfo_name ci)` >>
  simp [CL_installBasisDecl_CheckM_def, CL_Except_bind_simps] >> metis_tac []
QED
