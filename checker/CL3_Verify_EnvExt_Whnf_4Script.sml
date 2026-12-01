Theory CL3_Verify_EnvExt_Whnf_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT_Verify_EnvWF CL_Verify_EnvWF_1 CL_Verify_InferLemmas_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3
  CL3_Verify_EnvExt_Whnf_1 CL3_Verify_EnvExt_Whnf_2 CL3_Verify_EnvExt_Whnf_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.whnfCoreBody_rel  Verify_EnvExt_Whnf.lean:534 *)
Theorem CL_Verify_whnfCoreBody_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (c:bool) (e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_whnfCoreBody_CheckM mode r2 env2 c d e)
            (CL_whnfCoreBody_CheckM mode r1 env1 c d e)))
Proof
  rpt strip_tac >>
  Cases_on `e` >> simp [CL_whnfCoreBody_CheckM_def, CL_Verify_Rel_ok, CL_Verify_Rel_err]
  >~ [`CL_Verify_Rel _ ((rr:CL_CoreFns_CheckM).whnfCore _ _ (CL_Expr_instantiate1 _ _ 0)) _`] >-
    (fs [CL_Verify_res_let, CL_Verify_KR_def, CL_Verify_res_instantiate1])
  >~ [`CL_Verify_Rel _ (CL_Except_bind _ _) _`] >-
    (fs [CL_Verify_res_app] >>
     irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >> conj_tac
     >- (qx_gen_tac `w` >> strip_tac >> Cases_on `w` >> simp [] >>
         ((rename1 `CL_Expr_instantiate1 _ _ 0` >>
              fs [CL_Verify_res_lam, CL_Verify_KR_def, CL_Verify_res_instantiate1]) ORELSE
         (irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_ResO env1` >> conj_tac
         >- (qx_gen_tac `oo` >> Cases_on `oo` >>
             simp [CL_Verify_ResO_def, CL_Verify_Rel_ok, CL_Verify_res_app] >>
             fs [CL_Verify_KR_def]) >>
         irule CL_Verify_iotaRec_rel >> simp [CL_Verify_res_app]))) >>
     fs [CL_Verify_KR_def]) >>
  rename1 `CL_Expr_proj sn i pe` >>
  `IS_SOME (CL_Env_findQ env1 sn) /\ CL_Verify_Res env1 pe` by
    fs [CL_Verify_res_proj] >>
  Cases_on `c` >> simp [] >>
  (irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >> conj_tac
  >- (qx_gen_tac `w` >> strip_tac >> simp [] >>
      irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_ResO env1` >> conj_tac
      >- (qx_gen_tac `oo` >> Cases_on `oo` >>
          simp [CL_Verify_ResO_def, CL_Verify_Rel_ok] >> fs [CL_Verify_KR_def]) >>
      irule CL_Verify_reduceProjCore_rel >> simp []) >>
  fs [CL_Verify_KR_def])
QED

(* Lean: ConLeche.Verify.whnfLoop_rel  Verify_EnvExt_Whnf.lean:578 *)
Theorem CL_Verify_whnfLoop_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(n:num) (e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_whnfLoop_CheckM r2 env2 d n e)
            (CL_whnfLoop_CheckM r1 env1 d n e)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  Induct_on `n`
  >- simp [CL_whnfLoop_CheckM_def, CL_Verify_Rel_err] >>
  rpt strip_tac >> simp [CL_whnfLoop_CheckM_def, CL_whnfStep_CheckM_def] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >> conj_tac
  >- (qx_gen_tac `w` >> strip_tac >> simp [] >>
      irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_ResO env1` >> conj_tac
      >- (qx_gen_tac `oo` >> Cases_on `oo`
          >- (simp [CL_Verify_ResO_def] >>
              `CL_unfoldDefinition env2 w = CL_unfoldDefinition env1 w` by
                metis_tac [CL_Verify_unfoldDefinition_ext] >>
              Cases_on `CL_unfoldDefinition env1 w` >>
              fs [CL_Verify_Rel_ok] >>
              metis_tac [CL_Verify_res_unfoldDefinition]) >>
          simp [CL_Verify_ResO_def] >> strip_tac >> IF_CASES_TAC >>
          simp [CL_Verify_Rel_ok]) >>
      irule CL_Verify_reduceNat_rel >> simp []) >>
  fs [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.ensureSort_rel  Verify_EnvExt_Whnf.lean:599 *)
Theorem CL_Verify_ensureSort_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_Verify_Rel CL_Verify_TT (CL_ensureSort_CheckM r2 env2 d e) (CL_ensureSort_CheckM r1 env1 d e))
Proof
  rpt strip_tac >> simp [CL_ensureSort_CheckM_def] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `y` >> simp [CL_Verify_Rel_triv]) >>
  fs [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.checkGuardRows_rel  Verify_EnvExt_Whnf.lean:607 *)
Theorem CL_Verify_checkGuardRows_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(inf2:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (inf1:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(d:num) (e:CL_Expr).
          CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (inf2 d e) (inf1 d e)) ==>
       (!(guardSort:CL_Level) (rows:(num # CL_Expr) list).
          (!(row:num # CL_Expr). MEM row rows ==> CL_Verify_Res env1 (SND row)) ==>
          CL_Verify_Rel CL_Verify_TT (CL_checkGuardRows_CheckM inf2 r2.whnf guardSort rows)
            (CL_checkGuardRows_CheckM inf1 r1.whnf guardSort rows)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >>
  Induct_on `rows` >- simp [CL_checkGuardRows_CheckM_def, CL_Verify_Rel_triv] >>
  qx_gen_tac `row` >> PairCases_on `row` >> strip_tac >>
  `CL_Verify_Res env1 row1` by
    (first_x_assum (qspec_then `(row0,row1)` mp_tac) >> simp []) >>
  `CL_Verify_Rel CL_Verify_TT
     (CL_checkGuardRows_CheckM inf2 r2.whnf guardSort rows)
     (CL_checkGuardRows_CheckM inf1 r1.whnf guardSort rows)` by metis_tac [MEM] >>
  simp [CL_checkGuardRows_CheckM_def] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >> simp [] >> irule CL_Verify_Rel_bind >>
      qexists_tac `CL_Verify_Res env1` >> conj_tac
      >- (qx_gen_tac `w` >> disch_tac >> Cases_on `w` >> simp [CL_Verify_Rel_triv] >>
          IF_CASES_TAC >> simp [CL_Except_bind_simps, CL_Verify_Rel_triv]) >>
      fs [CL_Verify_KR_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.Verify.projGuardSort_rel  Verify_EnvExt_Whnf.lean:624 *)
Theorem CL_Verify_projGuardSort_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       CL_Verify_Res env1 cvT.type ==>
       CL_Verify_Rel CL_Verify_TT (CL_projGuardSort_CheckM r2.whnf cvT caps us)
         (CL_projGuardSort_CheckM r1.whnf cvT caps us))
Proof
  rpt strip_tac >> simp [CL_projGuardSort_CheckM_def] >>
  Cases_on `CL_formerResSort cvT.type` >> simp [CL_Verify_Rel_triv] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_TT` >> conj_tac
  >- (qx_gen_tac `oo` >> strip_tac >> Cases_on `oo` >> simp [CL_Verify_Rel_triv]) >>
  irule CL_Verify_formerSortLoop_rel >> qexists_tac `env1` >> simp [CL_Verify_res_inst]
QED

(* Lean: ConLeche.Verify.checkProjGuard_rel  Verify_EnvExt_Whnf.lean:635 *)
Theorem CL_Verify_checkProjGuard_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(inf2:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (inf1:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(d:num) (e:CL_Expr).
          CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (inf2 d e) (inf1 d e)) ==>
       (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
          CL_Env_findProjQ env1 TT i = SOME entry ==>
          (!(us:CL_Level list).
             CL_Verify_Rel CL_Verify_TT (CL_checkProjGuard_CheckM inf2 r2.whnf env2 entry us)
               (CL_checkProjGuard_CheckM inf1 r1.whnf env1 entry us))))
Proof
  rpt strip_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  `IS_SOME (CL_Env_findQ env1 entry.structName)` by
    (drule_then strip_assume_tac CL_Env_findProjQ_some >>
     `CL_TableWF env1 tbl` by
       metis_tac [CL_EnvWF_table, CL_Verify_StoredFacts_def] >>
     fs [CL_ProjTable_entry_def, CL_TableWF_def]) >>
  `CL_Env_findQ env2 entry.structName = CL_Env_findQ env1 entry.structName` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  `CL_projGuardRows (CL_Env_findQ env2) entry us =
   CL_projGuardRows (CL_Env_findQ env1) entry us` by
    metis_tac [CL_Verify_projGuardRows_ext, CL_Verify_StoredFacts_entryCtors] >>
  simp [CL_checkProjGuard_CheckM_def] >>
  Cases_on `CL_Env_findQ env1 entry.structName` >> simp [CL_Verify_Rel_triv] >>
  Cases_on `x` >> simp [CL_Verify_Rel_triv] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_TT` >> conj_tac
  >- (qx_gen_tac `oo` >> Cases_on `oo` >> simp [CL_Verify_Rel_triv, CL_Verify_TT_def] >>
      Cases_on `CL_projGuardRows (CL_Env_findQ env1) entry us` >>
      simp [CL_Verify_Rel_triv] >>
      irule CL_Verify_checkGuardRows_rel >> qexists_tac `env1` >>
      metis_tac [CL_Verify_res_projGuardRows]) >>
  irule CL_Verify_projGuardSort_rel >> qexists_tac `env1` >>
  metis_tac [CL_Verify_StoredFacts_type, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Verify.inferConst_rel  Verify_EnvExt_Whnf.lean:661 *)
Theorem CL_Verify_inferConst_rel:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(n:CL_Name) (us:CL_Level list).
       IS_SOME (CL_Env_findQ env1 n) ==>
       CL_Verify_Rel (CL_Verify_Res env1)
         (case CL_Env_findQ env2 n of
            NONE => CL_Except_error (CL_unknownConstError n)
          | SOME (ci:CL_ConstantInfo) =>
                (let cv = CL_ConstantInfo_toConstantVal ci in
                 let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
                 if LENGTH us = LENGTH cv.levelParams then
                   xdo_jp ()
                 else
                   CL_Except_bind (CL_Except_error
                        (CL_CheckError_invalid
                           (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n))) (\(xr:unit).
                   xdo_jp xr)))
         (case CL_Env_findQ env1 n of
            NONE => CL_Except_error (CL_unknownConstError n)
          | SOME (ci:CL_ConstantInfo) =>
                (let cv = CL_ConstantInfo_toConstantVal ci in
                 let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
                 if LENGTH us = LENGTH cv.levelParams then
                   xdo_jp ()
                 else
                   CL_Except_bind (CL_Except_error
                        (CL_CheckError_invalid
                           (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n))) (\(xr:unit).
                   xdo_jp xr))))
Proof
  rpt strip_tac >>
  `CL_Env_findQ env2 n = CL_Env_findQ env1 n` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  Cases_on `CL_Env_findQ env1 n` >> gvs [] >>
  IF_CASES_TAC >> simp [CL_Except_bind_simps, CL_Verify_Rel_ok, CL_Verify_Rel_err] >>
  irule CL_Verify_Rel_ok >> irule CL_Verify_res_inst >>
  metis_tac [CL_Verify_EnvExt_def, CL_Verify_StoredFacts_type]
QED

(* Lean: ConLeche.Verify.res_typeAt  Verify_EnvExt_Whnf.lean:687 *)
Theorem CL_Verify_res_typeAt:
  !(env1:CL_Env).
    CL_Verify_StoredFacts env1 ==>
    (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env1 TT i = SOME entry ==>
       (!(us:CL_Level list) (targs:CL_Expr list) (pe:CL_Expr).
          LENGTH targs = entry.numParams ==>
          (!(a:CL_Expr). MEM a targs ==> CL_Verify_Res env1 a) ==>
          CL_Verify_Res env1 pe ==>
          CL_Verify_Res env1 (CL_ProjEntry_typeAt entry us targs pe)))
Proof
  rpt strip_tac >> simp [CL_ProjEntry_typeAt_eq_instSpine] >>
  irule CL_Verify_res_instSpine >> simp [MEM_APPEND] >>
  metis_tac [CL_Verify_res_inst, CL_Verify_StoredFacts_entryBody]
QED
