Theory CL3_Verify_EnvWF_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_Level
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT_Verify_Inductives_NestedRead CL_Kernel_Name_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_ConstWF_cons_local:
  !c env d. CL_ConstWF env d ==>
    CL_ConstWF <| consts := c :: env.consts; tables := env.tables |> d
Proof
  simp [CL_ConstWF_def, CL_NestedRead_def] >>
  rpt strip_tac >> res_tac >> gvs [] >>
  metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.EnvWF.cons  Verify_EnvWF.lean:482 *)
Theorem CL_EnvWF_cons:
  !(c:CL_ConstantInfo) (env:CL_Env).
    CL_litShapeOk c ==>
    CL_EnvWF env ==>
    CL_ConstWF <| consts := (c :: env.consts) ; tables := env.tables |> c ==>
    CL_IndWF c ==>
    CL_CtorWF c ==>
    CL_RuleWF c ==>
    CL_EnvWF <| consts := (c :: env.consts) ; tables := env.tables |>
Proof
  simp [CL_EnvWF_def] >>
  metis_tac [CL_ConstWF_cons_local, CL_TableWF_cons]
QED
(* Lean: ConLeche.Expr.constsResolve_eq_of_find  Verify_EnvWF.lean:511 *)
Theorem CL_Expr_constsResolve_eq_of_find:
  !(env:CL_Env) (env':CL_Env).
    CL_Env_findQ env' = CL_Env_findQ env ==>
    (!(e:CL_Expr). CL_Expr_constsResolve env' e <=> CL_Expr_constsResolve env e)
Proof
  rw [FUN_EQ_THM] >>
  metis_tac [CL_Expr_constsResolve_of_find]
QED
(* Lean: ConLeche.ConstWF.of_find  Verify_EnvWF.lean:521 *)
Theorem CL_ConstWF_of_find:
  !(env:CL_Env) (env':CL_Env).
    CL_Env_findQ env' = CL_Env_findQ env ==> (!(c:CL_ConstantInfo). CL_ConstWF env c ==> CL_ConstWF env' c)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >>
  drule_then (fn th => fs [CL_ConstWF_def, CL_NestedRead_def, th])
    CL_Expr_constsResolve_eq_of_find >>
  rpt strip_tac >> res_tac >> metis_tac []
QED
(* Lean: ConLeche.TableWF.of_find  Verify_EnvWF.lean:555 *)
Theorem CL_TableWF_of_find:
  !(env:CL_Env) (env':CL_Env).
    CL_Env_findQ env' = CL_Env_findQ env ==> (!(t:CL_ProjTable). CL_TableWF env t ==> CL_TableWF env' t)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >>
  drule_then (fn th => fs [CL_TableWF_def, th])
    CL_Expr_constsResolve_eq_of_find >>
  rpt strip_tac >> res_tac >> metis_tac []
QED
(* Lean: ConLeche.EnvWF.pushTable  Verify_EnvWF.lean:563 *)
Theorem CL_EnvWF_pushTable:
  !(env:CL_Env) (t:CL_ProjTable).
    CL_EnvWF env ==> CL_TableWF env t ==> CL_EnvWF <| consts := env.consts ; tables := (t :: env.tables) |>
Proof
  simp [CL_EnvWF_def] >>
  metis_tac [CL_Env_findQ_pushTable, CL_ConstWF_of_find, CL_TableWF_of_find]
QED
Theorem CL_Env_findQ_tables_local:
  !env tables. CL_Env_findQ <| consts := env.consts; tables := tables |> = CL_Env_findQ env
Proof
  simp [FUN_EQ_THM, CL_Env_findQ_def]
QED

(* Lean: ConLeche.EnvWF.pushTables  Verify_EnvWF.lean:574 *)
Theorem CL_EnvWF_pushTables:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(Q:CL_ProjTable list).
       (!(t:CL_ProjTable). MEM t Q ==> CL_TableWF env t) ==>
       CL_EnvWF <| consts := env.consts ; tables := (Q ++ env.tables) |>)
Proof
  simp [CL_EnvWF_def, MEM_APPEND] >>
  metis_tac [CL_Env_findQ_tables_local, CL_ConstWF_of_find, CL_TableWF_of_find]
QED
(* Lean: ConLeche.nodup_of_nameNodup  Verify_EnvWF.lean:585 *)
Theorem CL_nodup_of_nameNodup:
  !(ns:CL_Name list). CL_Name_nodup ns ==> ALL_DISTINCT ns
Proof
  Induct_on `ns` >> simp [CL_Name_nodup_def]
QED
