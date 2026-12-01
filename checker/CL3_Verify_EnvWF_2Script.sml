Theory CL3_Verify_EnvWF_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_Level
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Name_1
  CLT_Kernel_Basis_Names CL3_Verify_EnvWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Env.find?_cons_of_fresh  Verify_EnvWF.lean:282 *)
Theorem CL_Env_findQ_cons_of_fresh:
  !(c:CL_ConstantInfo) (env:CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env (CL_ConstantInfo_name c) = NONE ==>
    CL_Env_findQ env n = SOME ci ==>
    CL_Env_findQ <| consts := (c :: env.consts) ; tables := env.tables |> n = SOME ci
Proof
  rw [CL_Env_findQ_def, FIND_thm] >> TRY IF_CASES_TAC >> gvs []
QED
(* Lean: ConLeche.Env.find?_cons_of_isSome  Verify_EnvWF.lean:292 *)
Theorem CL_Env_findQ_cons_of_isSome:
  !(c:CL_ConstantInfo) (env:CL_Env) (n:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c) = NONE ==>
    IS_SOME (CL_Env_findQ env n) ==>
    CL_Env_findQ <| consts := (c :: env.consts) ; tables := env.tables |> n = CL_Env_findQ env n
Proof
  rw [CL_Env_findQ_def, FIND_thm] >> TRY IF_CASES_TAC >> gvs []
QED
Theorem CL3_Env_find_cons_isSome[local]:
  !c env n. IS_SOME (CL_Env_findQ env n) ==>
    IS_SOME (CL_Env_findQ <|consts := c :: env.consts; tables := env.tables|> n)
Proof
  rw [CL_Env_findQ_def, FIND_thm] >> IF_CASES_TAC >> simp []
QED

Theorem CL3_EnvWF_find_none[local]:
  !P l. (!x. MEM x l ==> ~P x) ==> FIND P l = NONE
Proof
  gen_tac >> Induct >> simp [FIND_thm] >> metis_tac []
QED

Theorem CL3_EnvWF_find_missing_table[local]:
  !env n. CL_EnvWF env /\ ~IS_SOME (CL_Env_findQ env n) ==>
    FIND (\(t:CL_ProjTable). t.structName = n) env.tables = NONE
Proof
  rpt strip_tac >>
  match_mp_tac (ISPECL [``\(t:CL_ProjTable). t.structName = n``,
                        ``(env:CL_Env).tables``] CL3_EnvWF_find_none) >>
  BETA_TAC >> rpt strip_tac >>
  rename1 `MEM t env.tables` >>
  `CL_TableWF env t` by metis_tac [CL_EnvWF_def] >>
  gvs [CL_TableWF_def]
QED

(* Lean: ConLeche.EnvWF.findTable?_cons  Verify_EnvWF.lean:302 *)
Theorem CL_EnvWF_findTableQ_cons:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantInfo).
       CL_Env_findQ env (CL_ConstantInfo_name c) = NONE ==>
       (!(TT:CL_Name).
          CL_Env_findTableQ <| consts := (c :: env.consts) ; tables := env.tables |> TT =
            CL_Env_findTableQ env TT))
Proof
  rpt strip_tac >>
  Cases_on `IS_SOME (CL_Env_findQ env TT)`
  >- (qspecl_then [`c`, `env`, `TT`] mp_tac CL3_Env_find_cons_isSome >>
      simp [CL_Env_findTableQ_def]) >>
  qspecl_then [`env`, `TT`] mp_tac CL3_EnvWF_find_missing_table >>
  impl_tac >- metis_tac [] >>
  simp [CL_Env_findTableQ_def]
QED
(* Lean: ConLeche.EnvWF.findProj?_cons  Verify_EnvWF.lean:322 *)
Theorem CL_EnvWF_findProjQ_cons:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantInfo).
       CL_Env_findQ env (CL_ConstantInfo_name c) = NONE ==>
       (!(TT:CL_Name) (i:num).
          CL_Env_findProjQ <| consts := (c :: env.consts) ; tables := env.tables |> TT i =
            CL_Env_findProjQ env TT i))
Proof
  rpt strip_tac >>
  simp [CL_Env_findProjQ_def, CL_EnvWF_findTableQ_cons]
QED
(* Lean: ConLeche.EnvWF.findTable?_extend  Verify_EnvWF.lean:328 *)
Theorem CL_EnvWF_findTableQ_extend:
  !(env0:CL_Env) (env:CL_Env).
    CL_EnvWF env0 ==>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env0 n) ==> IS_SOME (CL_Env_findQ env n)) ==>
    env.tables = env0.tables ==>
    (!(TT:CL_Name). CL_Env_findTableQ env TT = CL_Env_findTableQ env0 TT)
Proof
  rpt strip_tac >>
  Cases_on `IS_SOME (CL_Env_findQ env0 TT)`
  >- (`IS_SOME (CL_Env_findQ env TT)` by metis_tac [] >>
      simp [CL_Env_findTableQ_def]) >>
  qspecl_then [`env0`, `TT`] mp_tac CL3_EnvWF_find_missing_table >>
  impl_tac >- metis_tac [] >>
  simp [CL_Env_findTableQ_def]
QED
(* Lean: ConLeche.EnvWF.findProj?_extend  Verify_EnvWF.lean:348 *)
Theorem CL_EnvWF_findProjQ_extend:
  !(env0:CL_Env) (env:CL_Env).
    CL_EnvWF env0 ==>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env0 n) ==> IS_SOME (CL_Env_findQ env n)) ==>
    env.tables = env0.tables ==>
    (!(TT:CL_Name) (i:num). CL_Env_findProjQ env TT i = CL_Env_findProjQ env0 TT i)
Proof
  rpt strip_tac >>
  drule_all CL_EnvWF_findTableQ_extend >>
  disch_then (qspec_then `TT` assume_tac) >>
  simp [CL_Env_findProjQ_def]
QED
(* Lean: ConLeche.Expr.constsResolve_of_find  Verify_EnvWF.lean:355 *)
Theorem CL_Expr_constsResolve_of_find:
  !(env:CL_Env) (env':CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ env' n)) ==>
    (!(e:CL_Expr). CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env' e)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_constsResolve_def] >>
  rpt strip_tac >>
  TRY (rename1 `CL_Expr_constsResolve _ (CL_Expr_lit l)` >> Cases_on `l`) >>
  fs [CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Expr.constsResolve_mono  Verify_EnvWF.lean:407 *)
Theorem CL_Expr_constsResolve_mono:
  !(c:CL_ConstantInfo) (env:CL_Env) (e:CL_Expr).
    CL_Expr_constsResolve env e ==>
    CL_Expr_constsResolve <| consts := (c :: env.consts) ; tables := env.tables |> e
Proof
  rpt strip_tac >>
  metis_tac [CL_Expr_constsResolve_of_find, CL3_Env_find_cons_isSome]
QED
(* Lean: ConLeche.Expr.constsResolve_instantiate1  Verify_EnvWF.lean:415 *)
Theorem CL_Expr_constsResolve_instantiate1:
  !(env:CL_Env) (d:num) (ty:CL_Expr).
    CL_Expr_constsResolve env ty ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_constsResolve env e ==>
       CL_Expr_constsResolve env (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_constsResolve_def] >>
  rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Expr.constsResolve_instantiateLevelParams  Verify_EnvWF.lean:427 *)
Theorem CL_Expr_constsResolve_instantiateLevelParams:
  !(env:CL_Env) (ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_constsResolve env (CL_Expr_instantiateLevelParams ks us e) <=> CL_Expr_constsResolve env e
Proof
  ntac 3 gen_tac >> Induct >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Expr.constsResolve_piResult  Verify_EnvWF.lean:434 *)
Theorem CL_Expr_constsResolve_piResult:
  !(env:CL_Env) (e:CL_Expr). CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env (CL_Expr_piResult e)
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_piResult_def, CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Expr.constsResolve_getAppFn  Verify_EnvWF.lean:448 *)
Theorem CL_Expr_constsResolve_getAppFn:
  !(env:CL_Env) (e:CL_Expr). CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env (CL_Expr_getAppFn e)
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_getAppFn_def, CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Expr.find?_isSome_of_piResult_getAppFn_const  Verify_EnvWF.lean:461 *)
Theorem CL_Expr_findQ_isSome_of_piResult_getAppFn_const:
  !(env:CL_Env) (e:CL_Expr) (TT:CL_Name) (us:CL_Level list).
    CL_Expr_constsResolve env e ==>
    CL_Expr_getAppFn (CL_Expr_piResult e) = CL_Expr_const TT us ==>
    IS_SOME (CL_Env_findQ env TT)
Proof
  rpt strip_tac >>
  drule_then (mp_tac o MATCH_MP CL_Expr_constsResolve_getAppFn)
    CL_Expr_constsResolve_piResult >>
  simp [CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.TableWF.cons  Verify_EnvWF.lean:472 *)
Theorem CL_TableWF_cons:
  !(c:CL_ConstantInfo) (env:CL_Env) (t:CL_ProjTable).
    CL_TableWF env t ==> CL_TableWF <| consts := (c :: env.consts) ; tables := env.tables |> t
Proof
  rw [CL_TableWF_def] >>
  metis_tac [CL3_Env_find_cons_isSome, CL_Expr_constsResolve_mono]
QED
