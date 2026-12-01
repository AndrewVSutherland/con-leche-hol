Theory CL3_Verify_EnvExt_Reads_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_Verify_EnvWF_1 CLT_Verify_Inductives_NestedRead CL_Verify_InstSpine_1
  CL3_Kernel_CoreDefs_1 CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.StoredFacts.entryBody  Verify_EnvExt_Reads.lean:202 *)
Theorem CL_Verify_StoredFacts_entryBody:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    (!(TT:CL_Name) (i:num) (e:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME e ==> CL_Verify_Res env e.body)
Proof
  rpt strip_tac >> drule CL_Env_findProjQ_some >> strip_tac >>
  fs [CL_Verify_StoredFacts_def] >> drule_all CL_EnvWF_table >>
  simp [CL_TableWF_def, CL_ProjTable_entry_def, CL_Verify_Res_def] >>
  strip_tac >>
  `oEL i tbl.bodies = SOME (EL i tbl.bodies)` by simp [oEL_EQ_EL] >>
  fs [CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.isCtorApp_ext  Verify_EnvExt_Reads.lean:220 *)
Theorem CL_Verify_isCtorApp_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> (CL_isCtorApp env2 e <=> CL_isCtorApp env1 e))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_isCtorApp_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
(* Lean: ConLeche.Verify.etaCtorShape_ext  Verify_EnvExt_Reads.lean:226 *)
Theorem CL_Verify_etaCtorShape_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> (CL_etaCtorShape env2 e <=> CL_etaCtorShape env1 e))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_etaCtorShape_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
Theorem CL_Reads_ctor_family_ext[local]:
  !env1 env2 c (cv:CL_ConstantVal) nP nF TT.
    CL_Verify_EnvExt env1 env2 ==>
    CL_Env_findQ env1 c = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT) ==>
    CL_Env_findQ env2 TT = CL_Env_findQ env1 TT /\
    CL_Env_findTableQ env2 TT = CL_Env_findTableQ env1 TT
Proof
  rpt strip_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  `CL_EnvWF env1` by fs [CL_Verify_StoredFacts_def] >>
  drule_all CL_EnvWF_ctorHead >> strip_tac >>
  `CL_Verify_Res env1 cv.type` by
    metis_tac [CL_Verify_StoredFacts_type, CL_ConstantInfo_toConstantVal_def] >>
  `IS_SOME (CL_Env_findQ env1 TT)` by
    metis_tac [CL_Verify_res_piResult, CL_Verify_res_head] >>
  metis_tac [CL_Verify_EnvExt_find_of_isSome, CL_Verify_EnvExt_def]
QED

(* Lean: ConLeche.Verify.etaCtorPartial_ext  Verify_EnvExt_Reads.lean:233 *)
Theorem CL_Verify_etaCtorPartial_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> CL_etaCtorPartial env2 e = CL_etaCtorPartial env1 e)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_etaCtorPartial_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> strip_tac >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  drule_all CL_Reads_ctor_family_ext >> simp []
QED
(* Lean: ConLeche.Verify.ctorTarget_ext  Verify_EnvExt_Reads.lean:257 *)
Theorem CL_Verify_ctorTarget_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> CL_ctorTarget env2 e = CL_ctorTarget env1 e)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_hasFvar e` >> simp [CL_ctorTarget_def] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_ctorTarget_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> strip_tac >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  drule_all CL_Reads_ctor_family_ext >> simp []
QED
(* Lean: ConLeche.Verify.ctorTargetFor_ext  Verify_EnvExt_Reads.lean:283 *)
Theorem CL_Verify_ctorTargetFor_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(eager:bool) (oo:CL_Expr) (e:CL_Expr).
       CL_Verify_Res env1 e ==> CL_ctorTargetFor env2 eager oo e = CL_ctorTargetFor env1 eager oo e)
Proof
  rpt strip_tac >> drule_all CL_Verify_ctorTarget_ext >>
  simp [CL_ctorTargetFor_def]
QED
(* Lean: ConLeche.Verify.ctorHeadAgainst_ext  Verify_EnvExt_Reads.lean:289 *)
Theorem CL_Verify_ctorHeadAgainst_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(c:CL_Name) (w:CL_Expr).
       CL_Verify_Res env1 w ==> CL_ctorHeadAgainst env2 c w = CL_ctorHeadAgainst env1 c w)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn w` >> simp [CL_ctorHeadAgainst_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
(* Lean: ConLeche.Verify.res_peelPis  Verify_EnvExt_Reads.lean:298 *)
Theorem CL_Verify_res_peelPis:
  !(env1:CL_Env) (n:num) (e:CL_Expr) (r:CL_Expr).
    CL_Verify_Res env1 e ==> CL_Expr_peelPis n e = SOME r ==> CL_Verify_Res env1 r
Proof
  gen_tac >> Induct_on `n` >- simp [CL_Expr_peelPis_def] >>
  Cases_on `e` >> simp [CL_Expr_peelPis_def, CL_Verify_res_forall] >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.res_unitFieldTele  Verify_EnvExt_Reads.lean:310 *)
Theorem CL_Verify_res_unitFieldTele:
  !(env1:CL_Env) (cty:CL_Expr) (tele:CL_Expr) (n:num) (args:CL_Expr list).
    CL_Verify_Res env1 cty ==>
    (!(a:CL_Expr). MEM a args ==> CL_Verify_Res env1 a) ==>
    CL_unitFieldTele cty n args = SOME tele ==>
    CL_Verify_Res env1 tele
Proof
  rpt gen_tac >> rewrite_tac [CL_unitFieldTele_eq] >>
  Cases_on `CL_Expr_peelPis n cty` >> simp [] >>
  metis_tac [CL_Verify_res_peelPis, CL_Verify_res_instSpine]
QED
(* Lean: ConLeche.Verify.unfoldDefinition_ext  Verify_EnvExt_Reads.lean:322 *)
Theorem CL_Verify_unfoldDefinition_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> CL_unfoldDefinition env2 e = CL_unfoldDefinition env1 e)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_unfoldDefinition_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
(* Lean: ConLeche.Verify.unfoldableHead_ext  Verify_EnvExt_Reads.lean:329 *)
Theorem CL_Verify_unfoldableHead_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> (CL_unfoldableHead env2 e <=> CL_unfoldableHead env1 e))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_unfoldableHead_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
(* Lean: ConLeche.Verify.headHint_ext  Verify_EnvExt_Reads.lean:336 *)
Theorem CL_Verify_headHint_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> CL_headHint env2 e = CL_headHint env1 e)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_headHint_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> simp []
QED
(* Lean: ConLeche.Verify.unitLikeShape_ext  Verify_EnvExt_Reads.lean:342 *)
Theorem CL_Verify_unitLikeShape_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(w:CL_Expr). CL_Verify_Res env1 w ==> CL_unitLikeShape env2 w = CL_unitLikeShape env1 w)
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn w` >> simp [CL_unitLikeShape_def] >>
  drule_all CL_Verify_res_head >> strip_tac >>
  rename1 `IS_SOME (CL_Env_findQ _ family)` >>
  drule_all CL_Verify_EnvExt_find_of_isSome >> strip_tac >>
  `CL_Env_findTableQ env2 family = CL_Env_findTableQ env1 family` by
    fs [CL_Verify_EnvExt_def] >>
  simp [] >> Cases_on `CL_Env_findTableQ env1 family` >> simp [] >>
  rename1 `CL_Env_findTableQ _ _ = SOME tbl` >>
  `IS_SOME (CL_Env_findQ env1 (tbl:CL_ProjTable).ctor)` by
    metis_tac [CL_Verify_EnvExt_def, CL_Verify_StoredFacts_def] >>
  `CL_Env_findQ env2 (tbl:CL_ProjTable).ctor = CL_Env_findQ env1 (tbl:CL_ProjTable).ctor` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  simp []
QED
(* Lean: ConLeche.Verify.res_unitLikeShape  Verify_EnvExt_Reads.lean:358 *)
Theorem CL_Verify_res_unitLikeShape:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(w:CL_Expr) (tele:CL_Expr) (n:num).
       CL_Verify_Res env1 w ==> CL_unitLikeShape env1 w = SOME (tele, n) ==> CL_Verify_Res env1 tele)
Proof
  rpt strip_tac >> drule CL_unitLikeShape_some >> strip_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  `CL_Verify_Res env1 cvC.type` by
    metis_tac [CL_Verify_StoredFacts_type, CL_ConstantInfo_toConstantVal_def] >>
  irule CL_Verify_res_unitFieldTele >>
  metis_tac [CL_Verify_res_inst, CL_Verify_res_getAppArgs]
QED
