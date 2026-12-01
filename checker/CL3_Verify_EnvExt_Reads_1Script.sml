Theory CL3_Verify_EnvExt_Reads_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_Verify_EnvWF_1 CL_Kernel_ExprOps_1 CL3_Kernel_CoreDefs_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.StoredFacts  Verify_EnvExt_Reads.lean:24 *)
Definition CL_Verify_StoredFacts_def:
  CL_Verify_StoredFacts (env:CL_Env) <=>
    CL_EnvWF env /\
    (IS_SOME (CL_Env_findQ env CL_natName) \/
     IS_SOME (CL_Env_findQ env CL_natZeroName) \/
     IS_SOME (CL_Env_findQ env CL_natSuccName) ==>
     IS_SOME (CL_Env_findQ env CL_natName) /\
     IS_SOME (CL_Env_findQ env CL_natZeroName) /\
     IS_SOME (CL_Env_findQ env CL_natSuccName)) /\
    CL_RecCtorsStored env /\
    (!(TT:CL_Name) (tbl:CL_ProjTable).
       CL_Env_findTableQ env TT = SOME tbl ==> IS_SOME (CL_Env_findQ env tbl.ctor)) /\
    (IS_SOME (CL_Env_findQ env CL_natBeqName) \/ IS_SOME (CL_Env_findQ env CL_natBleName) ==>
     IS_SOME (CL_Env_findQ env CL_boolTrueName) /\ IS_SOME (CL_Env_findQ env CL_boolFalseName))
End
(* Lean: ConLeche.Verify.StoredFacts.entryCtors  Verify_EnvExt_Reads.lean:39 *)
Theorem CL_Verify_StoredFacts_entryCtors:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    (!(TT:CL_Name) (i:num) (e:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME e ==> IS_SOME (CL_Env_findQ env e.ctor))
Proof
  rw [CL_Verify_StoredFacts_def] >>
  drule CL_Env_findProjQ_some >>
  strip_tac >> gvs [CL_ProjTable_entry_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.EnvExt  Verify_EnvExt_Reads.lean:45 *)
Definition CL_Verify_EnvExt_def:
  CL_Verify_EnvExt (env1:CL_Env) (env2:CL_Env) <=>
    (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env1 n = SOME ci ==> CL_Env_findQ env2 n = SOME ci) /\
    (!(TT:CL_Name).
       IS_SOME (CL_Env_findQ env1 TT) ==> CL_Env_findTableQ env2 TT = CL_Env_findTableQ env1 TT) /\
    CL_Verify_StoredFacts env1
End
(* Lean: ConLeche.Verify.Res  Verify_EnvExt_Reads.lean:51 *)
Definition CL_Verify_Res_def:
  (CL_Verify_Res : CL_Env -> CL_Expr -> bool) (env:CL_Env) (e:CL_Expr) <=> CL_Expr_constsResolve env e
End
(* Lean: ConLeche.Verify.EnvExt.find_of_isSome  Verify_EnvExt_Reads.lean:56 *)
Theorem CL_Verify_EnvExt_find_of_isSome:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env1 n) ==> CL_Env_findQ env2 n = CL_Env_findQ env1 n)
Proof
  rw [CL_Verify_EnvExt_def] >>
  Cases_on `CL_Env_findQ env1 n` >> fs []
QED
(* Lean: ConLeche.Verify.EnvExt.findProj  Verify_EnvExt_Reads.lean:62 *)
Theorem CL_Verify_EnvExt_findProj:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(TT:CL_Name).
       IS_SOME (CL_Env_findQ env1 TT) ==>
       (!(i:num). CL_Env_findProjQ env2 TT i = CL_Env_findProjQ env1 TT i))
Proof
  rw [CL_Verify_EnvExt_def, CL_Env_findProjQ_def]
QED
(* Lean: ConLeche.Verify.res_of_find  Verify_EnvExt_Reads.lean:69 *)
Theorem CL_Verify_res_of_find:
  !(env:CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==> IS_SOME (CL_Env_findQ env n)
Proof
  simp []
QED
(* Lean: ConLeche.Verify.res_instantiate1  Verify_EnvExt_Reads.lean:73 *)
Theorem CL_Verify_res_instantiate1:
  !(env:CL_Env) (v:CL_Expr).
    CL_Verify_Res env v ==>
    (!(e:CL_Expr) (k:num). CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_instantiate1 e v k))
Proof
  rpt gen_tac >> simp [CL_Verify_Res_def] >> disch_tac >>
  Induct >> rw [CL_Expr_instantiate1_def, CL_Expr_constsResolve_def] >>
  rpt IF_CASES_TAC >> fs [CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_abstract1  Verify_EnvExt_Reads.lean:82 *)
Theorem CL_Verify_res_abstract1:
  !(env:CL_Env) (d:num) (e:CL_Expr) (k:num).
    CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_abstract1 e d k)
Proof
  PURE_REWRITE_TAC [CL_Verify_Res_def] >> ntac 2 gen_tac >> Induct >>
  rw [CL_Expr_abstract1_def, CL_Expr_constsResolve_def] >>
  rpt IF_CASES_TAC >> fs [CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_mkAppN  Verify_EnvExt_Reads.lean:91 *)
Theorem CL_Verify_res_mkAppN:
  !(env:CL_Env) (xs:CL_Expr list) (f:CL_Expr).
    CL_Verify_Res env f ==>
    (!(x:CL_Expr). MEM x xs ==> CL_Verify_Res env x) ==>
    CL_Verify_Res env (CL_Expr_mkAppN f xs)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  qpat_x_assum `!f. _ ==> _ ==> _` irule >>
  gvs [CL_Verify_Res_def, CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.res_getAppArgs  Verify_EnvExt_Reads.lean:100 *)
Theorem CL_Verify_res_getAppArgs:
  !(env:CL_Env) (e:CL_Expr).
    CL_Verify_Res env e ==> (!(x:CL_Expr). MEM x (CL_Expr_getAppArgs e) ==> CL_Verify_Res env x)
Proof
  PURE_REWRITE_TAC [CL_Verify_Res_def] >> gen_tac >> Induct >>
  rw [CL_Expr_getAppArgs_def, CL_Expr_constsResolve_def, MEM_APPEND] >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.res_instSpine  Verify_EnvExt_Reads.lean:113 *)
Theorem CL_Verify_res_instSpine:
  !(env:CL_Env) (args:CL_Expr list) (t:num) (e:CL_Expr).
    CL_Verify_Res env e ==>
    (!(a:CL_Expr). MEM a args ==> CL_Verify_Res env a) ==>
    CL_Verify_Res env (CL_Expr_instSpine args t e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_instSpine_def] >> rpt strip_tac >>
  qpat_x_assum `!t e. _ ==> _ ==> _` irule >>
  metis_tac [CL_Verify_res_instantiate1]
QED
(* Lean: ConLeche.Verify.res_instantiateList  Verify_EnvExt_Reads.lean:121 *)
Theorem CL_Verify_res_instantiateList:
  !(env:CL_Env) (vs:CL_Expr list).
    (!(v:CL_Expr). MEM v vs ==> CL_Verify_Res env v) ==>
    (!(e:CL_Expr) (d:num). CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_instantiateList e vs d))
Proof
  gen_tac >> Induct >> simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons] >>
  rpt strip_tac >> irule CL_Verify_res_instantiate1 >> metis_tac []
QED
(* Lean: ConLeche.Verify.res_inst  Verify_EnvExt_Reads.lean:130 *)
Theorem CL_Verify_res_inst:
  !(env:CL_Env) (ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_instantiateLevelParams ks us e)
Proof
  PURE_REWRITE_TAC [CL_Verify_Res_def] >> ntac 3 gen_tac >> Induct >>
  rw [CL_Expr_instantiateLevelParams_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_getAppFn  Verify_EnvExt_Reads.lean:134 *)
Theorem CL_Verify_res_getAppFn:
  !(env:CL_Env) (e:CL_Expr). CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_getAppFn e)
Proof
  PURE_REWRITE_TAC [CL_Verify_Res_def] >> ntac 1 gen_tac >> Induct >>
  rw [CL_Expr_getAppFn_def, CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.res_piResult  Verify_EnvExt_Reads.lean:137 *)
Theorem CL_Verify_res_piResult:
  !(env:CL_Env) (e:CL_Expr). CL_Verify_Res env e ==> CL_Verify_Res env (CL_Expr_piResult e)
Proof
  PURE_REWRITE_TAC [CL_Verify_Res_def] >> ntac 1 gen_tac >> Induct >>
  rw [CL_Expr_piResult_def, CL_Expr_constsResolve_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.res_head  Verify_EnvExt_Reads.lean:140 *)
Theorem CL_Verify_res_head:
  !(env:CL_Env) (e:CL_Expr) (c:CL_Name) (us:CL_Level list).
    CL_Verify_Res env e ==> CL_Expr_getAppFn e = CL_Expr_const c us ==> IS_SOME (CL_Env_findQ env c)
Proof
  rpt strip_tac >> drule CL_Verify_res_getAppFn >>
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
