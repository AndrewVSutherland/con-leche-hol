Theory CL3_Verify_Cached_DiscC3_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_CoreDefs CLT_Verify_Shift CLT_Kernel_Env CLT_Kernel_Name CLT3_Cached_CoreC CLT_Kernel_ExprOps
  CLT3_Kernel_FEnv CLT3_Kernel_Core CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Verify_EnvBound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_piResidual  Verify_Cached_DiscC3.lean:46 *)
Theorem CL_Cached_wscoped_piResidual:
  !(d:num) (t:CL_Expr) (ys:CL_Expr list).
    CL_Expr_WScoped d t ==> CL_Cached_AllWS d ys ==> CL_Cached_OptWS d (CL_piResidual t ys)
Proof
  rpt strip_tac >> Cases_on `CL_piResidual t ys` >>
  gvs [CL_Cached_OptWS_def, CL_Cached_AllWS_def] >>
  metis_tac [CL_piResidual_WScoped]
QED

(* Lean: ConLeche.Cached.MajorView.OK  Verify_Cached_DiscC3.lean:56 *)
Definition CL_Cached_MajorView_OK_def:
  ((CL_Cached_MajorView_OK : CL_Env -> CL_Cached_MajorView -> bool) (env:CL_Env)
     (CL_Cached_MajorView_ctor e cj usj cvj nP nF induct) <=>
     CL_Expr_getAppFn e = CL_Expr_const cj usj /\
     CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct)) /\
  ((CL_Cached_MajorView_OK : CL_Env -> CL_Cached_MajorView -> bool) (env:CL_Env)
     (CL_Cached_MajorView_stuck e) <=>
     ~CL_isCtorApp env e)
End

(* Lean: ConLeche.Cached.MajorView.OK_ctor  Verify_Cached_DiscC3.lean:64 *)
Theorem CL_Cached_MajorView_OK_ctor:
  !(env:CL_Env) (e:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name).
    CL_Cached_MajorView_OK env (CL_Cached_MajorView_ctor e cj usj cvj nP nF induct) <=>
      CL_Expr_getAppFn e = CL_Expr_const cj usj /\
      CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct)
Proof
  simp [CL_Cached_MajorView_OK_def]
QED

(* Lean: ConLeche.Cached.MajorView.OK_stuck  Verify_Cached_DiscC3.lean:69 *)
Theorem CL_Cached_MajorView_OK_stuck:
  !(env:CL_Env) (e:CL_Expr).
    CL_Cached_MajorView_OK env (CL_Cached_MajorView_stuck e) <=> ~CL_isCtorApp env e
Proof
  simp [CL_Cached_MajorView_OK_def]
QED

(* Lean: ConLeche.Cached.MajorView.expr_ctor  Verify_Cached_DiscC3.lean:72 *)
Theorem CL_Cached_MajorView_expr_ctor:
  !(e:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name).
    CL_Cached_MajorView_expr (CL_Cached_MajorView_ctor e cj usj cvj nP nF induct) = e
Proof
  simp [CL_Cached_MajorView_expr_def]
QED

(* Lean: ConLeche.Cached.MajorView.expr_stuck  Verify_Cached_DiscC3.lean:76 *)
Theorem CL_Cached_MajorView_expr_stuck:
  !(e:CL_Expr). CL_Cached_MajorView_expr (CL_Cached_MajorView_stuck e) = e
Proof
  simp [CL_Cached_MajorView_expr_def]
QED

(* Lean: ConLeche.Cached.MajorView.isCtor_stuck  Verify_Cached_DiscC3.lean:82 *)
Theorem CL_Cached_MajorView_isCtor_stuck:
  !(e:CL_Expr). ~CL_Cached_MajorView_isCtor (CL_Cached_MajorView_stuck e)
Proof
  simp [CL_Cached_MajorView_isCtor_def]
QED

(* Lean: ConLeche.Cached.MajorView.isCtor_of_OK  Verify_Cached_DiscC3.lean:85 *)
Theorem CL_Cached_MajorView_isCtor_of_OK:
  !(env:CL_Env) (v:CL_Cached_MajorView).
    CL_Cached_MajorView_OK env v ==>
    (CL_Cached_MajorView_isCtor v <=> CL_isCtorApp env (CL_Cached_MajorView_expr v))
Proof
  rpt gen_tac >> Cases_on `v` >>
  rw [CL_Cached_MajorView_OK_def, CL_Cached_MajorView_isCtor_def,
      CL_Cached_MajorView_expr_def, CL_isCtorApp_def]
QED

(* Lean: ConLeche.Cached.ctorViewC_expr  Verify_Cached_DiscC3.lean:95 *)
Theorem CL_Cached_ctorViewC_expr:
  !(fe:CL_FEnv). CL_FEnv_ok fe ==> (!(e:CL_Expr). CL_Cached_MajorView_expr (CL_Cached_ctorViewC fe e) = e)
Proof
  rpt strip_tac >> simp [CL_Cached_ctorViewC_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp [CL_Cached_MajorView_expr_def]
QED

(* Lean: ConLeche.Cached.ctorViewC_OK  Verify_Cached_DiscC3.lean:101 *)
Theorem CL_Cached_ctorViewC_OK:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_MajorView_OK env (CL_Cached_ctorViewC (CL_mkFEnv env) e)
Proof
  rpt gen_tac >> simp [CL_Cached_ctorViewC_def, CL_mkFEnv_findQ] >>
  BasicProvers.EVERY_CASE_TAC >> gvs [CL_Cached_MajorView_OK_def, CL_isCtorApp_def]
QED

(* Lean: ConLeche.Cached.isCtorApp_of_isStrLit  Verify_Cached_DiscC3.lean:116 *)
Theorem CL_Cached_isCtorApp_of_isStrLit:
  !(env:CL_Env) (e:CL_Expr). CL_Expr_isStrLit e ==> ~CL_isCtorApp env e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_isStrLit_def, CL_isCtorApp_def, CL_Expr_getAppFn_def] >>
  Cases_on `l` >> simp [CL_Expr_isStrLit_def, CL_isCtorApp_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Cached.iotaNumArgs_add  Verify_Cached_DiscC3.lean:132 *)
Theorem CL_Cached_iotaNumArgs_add:
  !(e:CL_Expr) (n:num). CL_Cached_iotaNumArgs e n = CL_Cached_iotaNumArgs e 0 + n
Proof
  Induct >> SIMP_TAC (srw_ss ()) [CL_Cached_iotaNumArgs_def] >> gen_tac >>
  rename1 `CL_Cached_iotaNumArgs f (n + 1) = _` >>
  qpat_x_assum `!n. CL_Cached_iotaNumArgs f n = _`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  simp [AC ADD_ASSOC ADD_COMM]
QED

Theorem iotaNumArgs_one[local]:
  !e. CL_Cached_iotaNumArgs e 1 = SUC (CL_Cached_iotaNumArgs e 0)
Proof
  gen_tac >> CONV_TAC (LAND_CONV (REWR_CONV CL_Cached_iotaNumArgs_add)) >>
  simp [ADD1]
QED

(* Lean: ConLeche.Cached.iotaNumArgs_eq_length  Verify_Cached_DiscC3.lean:140 *)
Theorem CL_Cached_iotaNumArgs_eq_length:
  !(e:CL_Expr). CL_Cached_iotaNumArgs e 0 = LENGTH (CL_Expr_getAppArgs e)
Proof
  Induct >> simp [CL_Cached_iotaNumArgs_def, CL_Expr_getAppArgs_def, iotaNumArgs_one]
QED

Theorem drop_lupdate_at[local]:
  !n (xs:'a list) a. n < LENGTH xs ==>
    DROP n (LUPDATE a n xs) = a :: DROP (SUC n) xs
Proof
  Induct >> Cases_on `xs` >> simp [LUPDATE_def, DROP_def]
QED

(* Lean: ConLeche.Cached.getAppArgsArrGo_toList  Verify_Cached_DiscC3.lean:147 *)
Theorem CL_Cached_getAppArgsArrGo_toList:
  !(e:CL_Expr) (acc:CL_Expr list).
    CL_Cached_iotaNumArgs e 0 <= LENGTH acc ==>
    CL_Cached_getAppArgsArrGo e (CL_Cached_iotaNumArgs e 0) acc =
      CL_Expr_getAppArgs e ++ DROP (CL_Cached_iotaNumArgs e 0) acc
Proof
  Induct >> simp [CL_Cached_iotaNumArgs_def, CL_Expr_getAppArgs_def,
                  iotaNumArgs_one, CL_Cached_getAppArgsArrGo_def] >>
  rpt strip_tac >> imp_res_tac OR_LESS >> imp_res_tac LESS_IMP_LESS_OR_EQ >>
  fs [drop_lupdate_at, GSYM APPEND_ASSOC]
QED

(* Lean: ConLeche.Cached.getAppArgsArr_toList  Verify_Cached_DiscC3.lean:167 *)
Theorem CL_Cached_getAppArgsArr_toList:
  !(e:CL_Expr). CL_Cached_getAppArgsArr e = CL_Expr_getAppArgs e
Proof
  simp [CL_Cached_getAppArgsArr_def, CL_Cached_getAppArgsArrGo_toList, LENGTH_REPLICATE]
QED
