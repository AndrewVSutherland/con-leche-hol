Theory CL3_Verify_EnvExt_Reads_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_Verify_StrLitExpr_1 CLT_Kernel_PropWhen CL3_Kernel_CoreDefs_1
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natLit_ext  Verify_EnvExt_Reads.lean:366 *)
Theorem CL_Verify_natLit_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    IS_SOME (CL_Env_findQ env1 CL_natName) \/
    IS_SOME (CL_Env_findQ env1 CL_natZeroName) \/
    IS_SOME (CL_Env_findQ env1 CL_natSuccName) ==>
    (CL_natLitStored env2 <=> CL_natLitStored env1)
Proof
rpt gen_tac >> disch_tac >> disch_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  `IS_SOME (CL_Env_findQ env1 CL_natName) /\
   IS_SOME (CL_Env_findQ env1 CL_natZeroName) /\
   IS_SOME (CL_Env_findQ env1 CL_natSuccName)` by fs [CL_Verify_StoredFacts_def] >>
  drule CL_Verify_EnvExt_find_of_isSome >> simp [CL_natLitStored_def]
QED
(* Lean: ConLeche.Verify.natLit_of_res  Verify_EnvExt_Reads.lean:373 *)
Theorem CL_Verify_natLit_of_res:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(n:num).
       CL_Verify_Res env1 (CL_Expr_lit (CL_Literal_natVal n)) ==>
       (CL_natLitStored env2 <=> CL_natLitStored env1))
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def] >>
  metis_tac [CL_Verify_natLit_ext]
QED
(* Lean: ConLeche.Verify.strLit_of_res  Verify_EnvExt_Reads.lean:379 *)
Theorem CL_Verify_strLit_of_res:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(s:CL_String).
       CL_Verify_Res env1 (CL_Expr_lit (CL_Literal_strVal s)) ==>
       (CL_strLitStored env2 <=> CL_strLitStored env1))
Proof
rpt gen_tac >> disch_tac >>
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def] >> rpt strip_tac >>
  drule CL_Verify_EnvExt_find_of_isSome >> simp [CL_strLitStored_def, CL_natLitStored_def]
QED
(* Lean: ConLeche.Verify.res_strLitToConstructor  Verify_EnvExt_Reads.lean:390 *)
Theorem CL_Verify_res_strLitToConstructor:
  !(env1:CL_Env) (s:CL_String).
    CL_Verify_Res env1 (CL_Expr_lit (CL_Literal_strVal s)) ==> CL_Verify_Res env1 (CL_strLitToConstructor s)
Proof
rpt gen_tac >>
  rewrite_tac [CL_Verify_Res_def, CL_strLitToConstructor_eq, CL_Expr_constsResolve_def] >>
  strip_tac >> conj_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  Induct_on `s` >> simp [CL_strLitList_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_litToCtorIfNat  Verify_EnvExt_Reads.lean:405 *)
Theorem CL_Verify_res_litToCtorIfNat:
  !(env1:CL_Env) (e:CL_Expr). CL_Verify_Res env1 e ==> CL_Verify_Res env1 (CL_litToCtorIfNat env1 e)
Proof
gen_tac >> Cases >> simp [CL_litToCtorIfNat_def] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >> simp [CL_litToCtorIfNat_def] >>
  rename1 `CL_Literal_natVal n` >> Cases_on `n` >>
  simp [CL_litToCtorIfNat_def, CL_natLitToConstructor_def, CL_Verify_Res_def,
        CL_Expr_constsResolve_def, CL_natLitStored_def]
QED
(* Lean: ConLeche.Verify.litToCtorIfNat_ext  Verify_EnvExt_Reads.lean:421 *)
Theorem CL_Verify_litToCtorIfNat_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr). CL_Verify_Res env1 e ==> CL_litToCtorIfNat env2 e = CL_litToCtorIfNat env1 e)
Proof
  rpt gen_tac >> disch_tac >> Cases >> simp [CL_litToCtorIfNat_def] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >> simp [CL_litToCtorIfNat_def] >>
  metis_tac [CL_Verify_natLit_of_res]
QED
(* Lean: ConLeche.Verify.res_unfoldDefinition  Verify_EnvExt_Reads.lean:428 *)
Theorem CL_Verify_res_unfoldDefinition:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(e:CL_Expr) (e':CL_Expr).
       CL_Verify_Res env1 e ==> CL_unfoldDefinition env1 e = SOME e' ==> CL_Verify_Res env1 e')
Proof
rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  simp [CL_unfoldDefinition_def] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >> rw [] >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  imp_res_tac CL_Verify_StoredFacts_value >>
  irule CL_Verify_res_mkAppN >> rpt strip_tac >>
  metis_tac [CL_Verify_res_inst, CL_Verify_res_getAppArgs]
QED
(* Lean: ConLeche.Verify.res_getD  Verify_EnvExt_Reads.lean:453 *)
Theorem CL_Verify_res_getD:
  !(env1:CL_Env) (l:CL_Expr list).
    (!(a:CL_Expr). MEM a l ==> CL_Verify_Res env1 a) ==>
    (!(i:num) (d:CL_Expr). CL_Verify_Res env1 d ==> CL_Verify_Res env1 (CL_List_getD l i d))
Proof
  rpt gen_tac >> strip_tac >> rpt strip_tac >>
  simp [CL_List_getD_def, CL_Option_getD_def] >>
  Cases_on `oEL i l` >> simp [] >>
  first_x_assum irule >> simp [MEM_EL] >> qexists_tac `i` >> fs [oEL_EQ_EL]
QED
(* Lean: ConLeche.Verify.unwrapIdDefs_ext  Verify_EnvExt_Reads.lean:460 *)
Theorem CL_Verify_unwrapIdDefs_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(fuel:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_unwrapIdDefs (CL_Env_findQ env2) fuel e = CL_unwrapIdDefs (CL_Env_findQ env1) fuel e /\
       CL_Verify_Res env1 (CL_unwrapIdDefs (CL_Env_findQ env1) fuel e))
Proof
rpt gen_tac >> disch_tac >> Induct >> simp [CL_unwrapIdDefs_def] >>
  rpt strip_tac >> Cases_on `CL_Expr_getAppFn e` >> simp [] >>
  rename1 `CL_Expr_getAppFn e = CL_Expr_const c us` >>
  `IS_SOME (CL_Env_findQ env1 c)` by metis_tac [CL_Verify_res_head] >>
  `CL_Env_findQ env2 c = CL_Env_findQ env1 c` by metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >> rw [] >>
  metis_tac [CL_Verify_res_getD, CL_Verify_res_getAppArgs]
QED
(* Lean: ConLeche.Verify.peelPisW_ext  Verify_EnvExt_Reads.lean:486 *)
Theorem CL_Verify_peelPisW_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(k:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_peelPisW (CL_Env_findQ env2) k e = CL_peelPisW (CL_Env_findQ env1) k e /\
       (!(r:CL_Expr). CL_peelPisW (CL_Env_findQ env1) k e = SOME r ==> CL_Verify_Res env1 r))
Proof
rpt gen_tac >> disch_tac >> Induct
  >- (rw [CL_peelPisW_def] >> metis_tac [CL_Verify_unwrapIdDefs_ext])
  >> rpt gen_tac >> strip_tac >>
  drule_then (qspec_then `4` (qspec_then `e` mp_tac)) CL_Verify_unwrapIdDefs_ext >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >> strip_tac >>
  Cases_on `e` >> gvs [CL_peelPisW_def, CL_Verify_res_forall] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs [CL_Verify_res_forall] >> metis_tac []
QED
(* Lean: ConLeche.Verify.res_binderDom  Verify_EnvExt_Reads.lean:507 *)
Theorem CL_Verify_res_binderDom:
  !(env1:CL_Env) (k:num) (e:CL_Expr) (d:CL_Expr).
    CL_Verify_Res env1 e ==> CL_Expr_binderDom k e = SOME d ==> CL_Verify_Res env1 d
Proof
gen_tac >> Induct >> Cases >> simp [CL_Expr_binderDom_def, CL_Verify_res_forall] >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.residualPeel_ext  Verify_EnvExt_Reads.lean:517 *)
Theorem CL_Verify_residualPeel_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(k:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_residualPW (CL_peelPisW (CL_Env_findQ env2) k e) =
         CL_residualPW (CL_peelPisW (CL_Env_findQ env1) k e))
Proof
  metis_tac [CL_Verify_peelPisW_ext]
QED
(* Lean: ConLeche.Verify.headTypePW_ext  Verify_EnvExt_Reads.lean:521 *)
Theorem CL_Verify_headTypePW_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(root:CL_Expr).
       CL_Verify_Res env1 root ==>
       (!(d:num) (h:CL_Expr) (n:num).
          CL_Verify_Res env1 h ==>
          CL_headTypePW (CL_Env_findQ env2) root d h n = CL_headTypePW (CL_Env_findQ env1) root d h n))
Proof
rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gen_tac >> Cases >> simp [CL_headTypePW_def, CL_Verify_res_const, CL_Verify_res_fvar]
  >- (rpt strip_tac >> IF_CASES_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
      metis_tac [CL_Verify_residualPeel_ext, CL_Verify_res_binderDom])
  >- metis_tac [CL_Verify_residualPeel_ext]
  >> rpt strip_tac >>
  rename1 `IS_SOME (CL_Env_findQ env1 c)` >>
  `CL_Env_findQ env2 c = CL_Env_findQ env1 c` by metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  rename1 `CL_Env_findQ env1 c = SOME ci` >>
  `CL_Verify_Res env1 (CL_ConstantInfo_toConstantVal ci).type`
    by metis_tac [CL_Verify_StoredFacts_type] >>
  `CL_residualPW (CL_peelPisW (CL_Env_findQ env2) n (CL_ConstantInfo_toConstantVal ci).type) =
   CL_residualPW (CL_peelPisW (CL_Env_findQ env1) n (CL_ConstantInfo_toConstantVal ci).type)`
    by metis_tac [CL_Verify_residualPeel_ext] >>
  simp []
QED
(* Lean: ConLeche.Verify.typeSortPWGo_ext  Verify_EnvExt_Reads.lean:549 *)
Theorem CL_Verify_typeSortPWGo_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(root:CL_Expr).
       CL_Verify_Res env1 root ==>
       (!(R:CL_Expr) (d:num).
          CL_Verify_Res env1 R ==>
          CL_typeSortPWGo (CL_Env_findQ env2) root R d = CL_typeSortPWGo (CL_Env_findQ env1) root R d))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `R` >> simp [CL_typeSortPWGo_def, CL_Verify_res_forall] >>
  rpt strip_tac >> irule CL_Verify_headTypePW_ext >>
  simp [CL_Verify_res_getAppFn]
QED
