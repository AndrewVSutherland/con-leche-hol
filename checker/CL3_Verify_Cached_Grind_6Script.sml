Theory CL3_Verify_Cached_Grind_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CL_Verify_Shift_1 CLT_Verify_Shift CL_Kernel_ExprOps_1 CL_Verify_InferLemmas_1
  CLT_Kernel_Name CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_FEnv CL3_Verify_InstSpine_1 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_open  Verify_Cached_Grind.lean:372 *)
Theorem CL_Cached_wscoped_open:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_WScoped d ty ==>
    CL_Expr_WScoped d e ==>
    CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k)
Proof
  metis_tac [CL_Expr_WScoped_instantiate1]
QED

(* Lean: ConLeche.Cached.wscoped_instantiateList  Verify_Cached_Grind.lean:380 *)
Theorem CL_Cached_wscoped_instantiateList:
  !(d:num) (e:CL_Expr).
    CL_Expr_WScoped d e ==>
    (!(vs:CL_Expr list) (k:num).
       CL_Cached_AllWS d vs ==> CL_Expr_WScoped d (CL_Expr_instantiateList e vs k))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons,
        CL_Cached_AllWS_cons_eq] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.Cached.instList_lam_eq  Verify_Cached_Grind.lean:395 *)
Theorem CL_Cached_instList_lam_eq:
  !(ty:CL_Expr) (body:CL_Expr) (ws:CL_Expr list).
    CL_Expr_instantiateList (CL_Expr_lam ty body) ws 0 =
      CL_Expr_lam (CL_Expr_instantiateList ty ws 0) (CL_Expr_instantiateList body ws 1)
Proof
  simp [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Cached.instList_forallE_eq  Verify_Cached_Grind.lean:401 *)
Theorem CL_Cached_instList_forallE_eq:
  !(ty:CL_Expr) (body:CL_Expr) (ws:CL_Expr list).
    CL_Expr_instantiateList (CL_Expr_forallE ty body) ws 0 =
      CL_Expr_forallE (CL_Expr_instantiateList ty ws 0) (CL_Expr_instantiateList body ws 1)
Proof
  simp [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Cached.wscoped_open_binder  Verify_Cached_Grind.lean:407 *)
Theorem CL_Cached_wscoped_open_binder:
  !(D:num) (D':num) (ty:CL_Expr) (body:CL_Expr) (ws:CL_Expr list).
    CL_Expr_WScoped D ty ==>
    CL_Expr_WScoped D (CL_Expr_instantiateList body ws 1) ==>
    D' = D + 1 ==>
    CL_Expr_WScoped D' (CL_Expr_instantiateList body (CL_Expr_fvar D ty :: ws) 0)
Proof
  simp [CL_Expr_instantiateList_cons] >> metis_tac [CL_Cached_wscoped_open]
QED

(* Lean: ConLeche.Cached.toListRev_push  Verify_Cached_Grind.lean:419 *)
Theorem CL_Cached_toListRev_push:
  !(a:'alpha list) (x:'alpha). REVERSE (SNOC x a) = x :: REVERSE a
Proof
  simp [REVERSE_SNOC]
QED

(* Lean: ConLeche.Cached.toListRev_singleton  Verify_Cached_Grind.lean:426 *)
Theorem CL_Cached_toListRev_singleton:
  !(x:'alpha). REVERSE [x] = [x]
Proof
  simp []
QED

(* Lean: ConLeche.Cached.toListRev_empty  Verify_Cached_Grind.lean:430 *)
Theorem CL_Cached_toListRev_empty:
  REVERSE [] = []
Proof
  simp []
QED

(* Lean: ConLeche.Cached.wscoped_mkAppN  Verify_Cached_Grind.lean:434 *)
Theorem CL_Cached_wscoped_mkAppN:
  !(d:num) (g:CL_Expr) (xs:CL_Expr list).
    CL_Expr_WScoped d g ==> CL_Cached_AllWS d xs ==> CL_Expr_WScoped d (CL_Expr_mkAppN g xs)
Proof
  simp [CL_Cached_AllWS_def] >> metis_tac [CL_Expr_WScoped_mkAppN]
QED

(* Lean: ConLeche.Cached.wscoped_getAppFn  Verify_Cached_Grind.lean:449 *)
Theorem CL_Cached_wscoped_getAppFn:
  !(d:num) (e:CL_Expr). CL_Expr_WScoped d e ==> CL_Expr_WScoped d (CL_Expr_getAppFn e)
Proof
  ACCEPT_TAC CL_Expr_WScoped_getAppFn
QED

(* Lean: ConLeche.Cached.allWS_getAppArgs  Verify_Cached_Grind.lean:455 *)
Theorem CL_Cached_allWS_getAppArgs:
  !(d:num) (e:CL_Expr). CL_Expr_WScoped d e ==> CL_Cached_AllWS d (CL_Expr_getAppArgs e)
Proof
  simp [CL_Cached_AllWS_def] >> metis_tac [CL_Expr_WScoped_getAppArgs]
QED

(* Lean: ConLeche.Cached.wscoped_instLevels  Verify_Cached_Grind.lean:461 *)
Theorem CL_Cached_wscoped_instLevels:
  !(d:num) (e:CL_Expr).
    ~CL_Expr_hasFvar e ==>
    (!(ps:CL_Name list) (us:CL_Level list). CL_Expr_WScoped d (CL_Expr_instantiateLevelParams ps us e))
Proof
  metis_tac [CL_wscoped_instLevels_of_not_hasFvar]
QED

(* Lean: ConLeche.Cached.mkFEnv_find_fun  Verify_Cached_Grind.lean:474 *)
Theorem CL_Cached_mkFEnv_find_fun:
  !(env:CL_Env). CL_FEnv_findQ (CL_mkFEnv env) = CL_Env_findQ env
Proof
  simp [FUN_EQ_THM, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.mkFEnv_findTable_fun  Verify_Cached_Grind.lean:480 *)
Theorem CL_Cached_mkFEnv_findTable_fun:
  !(env:CL_Env). CL_FEnv_findTableQ (CL_mkFEnv env) = CL_Env_findTableQ env
Proof
  simp [FUN_EQ_THM, CL_mkFEnv_findTableQ]
QED
