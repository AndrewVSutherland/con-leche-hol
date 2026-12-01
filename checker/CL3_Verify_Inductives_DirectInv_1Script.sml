Theory CL3_Verify_Inductives_DirectInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_CheckerBase CLT_Kernel_Env CLT_Kernel_Expr CLT_Verify_Inductives_NestedRead
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Verify_EnvWF CLT_Kernel_Name
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Env CL_Kernel_ExprOps_1 CL_Verify_InferLemmas_1
  CLT3_Kernel_Inductives_SumInstall CL3_Verify_ExceptBind_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_StructParts_1
  CL3_Kernel_Install_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structThrow_ne_ok  Verify_Inductives_DirectInv.lean:26 *)
Theorem CL_structThrow_ne_ok:
  !(e:CL_CheckError) (a:'alpha). CL_Except_error e = CL_Except_ok a ==> F
Proof
  simp []
QED

(* Lean: ConLeche.unwrapOr_ok  Verify_Inductives_DirectInv.lean:41 *)
Theorem CL_unwrapOr_ok:
  !(x:'alpha option) (e:CL_CheckError) (a:'alpha). CL_unwrapOr_CheckM x e = CL_Except_ok a ==> x = SOME a
Proof
  Cases >> simp [CL_unwrapOr_CheckM_def]
QED

(* Lean: ConLeche.structConstWF  Verify_Inductives_DirectInv.lean:50 *)
Theorem CL_structConstWF:
  !(env:CL_Env) (c:CL_ConstantInfo).
    ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal c).type ==>
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal c).levelParams
      (CL_ConstantInfo_toConstantVal c).type ==>
    CL_Expr_constsResolve env (CL_ConstantInfo_toConstantVal c).type ==>
    CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal c).type ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
       c = CL_ConstantInfo_defnInfo cv value hint ==>
       ~CL_Expr_hasFvar value /\
       CL_Expr_allLevelParamsDefined cv.levelParams value /\
       CL_Expr_constsResolve env value /\
       CL_Expr_looseBVarsBounded 0 value) ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          ~CL_Expr_hasFvar r.rhs /\
          CL_Expr_allLevelParamsDefined cv.levelParams r.rhs /\
          CL_Expr_constsResolve env r.rhs /\
          CL_Expr_looseBVarsBounded 0 r.rhs /\
          (!(lvls:CL_Level list) (pins:CL_Expr list).
             r.fire = CL_RecRuleFire_nested lvls pins ==>
             CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) cv.levelParams cv.type mI rP
               (LENGTH pins)
               lvls
               pins))) ==>
    CL_ConstWF env c
Proof
  REWRITE_TAC [CL_ConstWF_def] >> rpt gen_tac >> rpt disch_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.checkStructProjTable_inv  Verify_Inductives_DirectInv.lean:76 *)
Theorem CL_checkStructProjTable_inv:
  !(env:CL_Env) (t:CL_ProjTable).
    CL_checkStructProjTable_CheckM t env = CL_Except_ok () ==>
    (LENGTH t.bodies = t.numFields /\
     EVERY
       (\(b:CL_Expr).
          ((~CL_Expr_hasFvar b /\ CL_Expr_allLevelParamsDefined t.levelParams b) /\
           CL_Expr_constsResolve env b) /\
          CL_Expr_looseBVarsBounded (t.numParams + 1) b)
       t.bodies) /\
    IS_SOME (CL_Env_findQ env t.structName) /\
    CL_Env_findTableQ env t.structName = NONE
Proof
  rpt gen_tac >>
  simp [CL_checkStructProjTable_CheckM_def, CL_Except_bind_simps] >>
  Cases_on `CL_Env_findTableQ env t.structName` >>
  simp [] >> rpt (COND_CASES_TAC >> fs [])
QED

(* Lean: ConLeche.checkStructProjTable_mono  Verify_Inductives_DirectInv.lean:92 *)
Theorem CL_checkStructProjTable_mono:
  !(env:CL_Env) (env':CL_Env) (t:CL_ProjTable).
    (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci) ==>
    CL_Env_findTableQ env' t.structName = NONE ==>
    CL_checkStructProjTable_CheckM t env = CL_Except_ok () ==>
    CL_checkStructProjTable_CheckM t env' = CL_Except_ok ()
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> disch_then
    (strip_assume_tac o MATCH_MP CL_checkStructProjTable_inv) >>
  `!n. IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ env' n)` by
    (simp [IS_SOME_EXISTS] >> metis_tac []) >>
  `IS_SOME (CL_Env_findQ env' t.structName)` by metis_tac [] >>
  `!e. CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env' e` by
    metis_tac [CL_Expr_constsResolve_of_find] >>
  simp [CL_checkStructProjTable_CheckM_def, CL_Except_bind_simps, EVERY_MEM] >>
  fs [EVERY_MEM] >> metis_tac []
QED

(* Lean: ConLeche.checkStructProjTable_tableWF  Verify_Inductives_DirectInv.lean:118 *)
Theorem CL_checkStructProjTable_tableWF:
  !(env:CL_Env) (t:CL_ProjTable).
    CL_checkStructProjTable_CheckM t env = CL_Except_ok () ==> CL_TableWF env t
Proof
  rpt gen_tac >> disch_then
    (strip_assume_tac o MATCH_MP CL_checkStructProjTable_inv) >>
  simp [CL_TableWF_def] >> fs [EVERY_MEM, oEL_EQ_EL] >>
  metis_tac [EL_MEM]
QED

(* Lean: ConLeche.direct_table_wf  Verify_Inductives_DirectInv.lean:128 *)
Theorem CL_direct_table_wf:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(t:CL_ProjTable).
       CL_checkStructProjTable_CheckM t env = CL_Except_ok () ==>
       CL_EnvWF <| consts := env.consts ; tables := (t :: env.tables) |>)
Proof
  metis_tac [CL_EnvWF_pushTable, CL_checkStructProjTable_tableWF]
QED

(* Lean: ConLeche.blockTables_cons_some  Verify_Inductives_DirectInv.lean:137 *)
Theorem CL_blockTables_cons_some:
  !(p:CL_BlockShape) (ms:CL_MemberShape) (rest:CL_MemberShape list) (c:CL_ConstantVal # num).
    CL_MemberShape_structCtorQ ms = SOME c ==>
    (!(Q:CL_ProjTable list).
       CL_blockTables p (ms :: rest) = SOME Q ==>
       (?(bodies:CL_Expr list) (Qr:CL_ProjTable list).
          CL_structProjBodies ms.declared.name p.nP (SND c) (FST c).type = SOME bodies /\
          CL_blockTables p rest = SOME Qr /\
          Q =
            (<| structName := ms.declared.name ; levelParams := CL_BlockShape_lps p ; numParams := p.nP ; ctor := (FST c).name ; numFields := SND c ; bodies := bodies |> : CL_ProjTable) ::
              Qr))
Proof
  rpt gen_tac >> disch_tac >> simp [Once CL_blockTables_def] >>
  Cases_on `CL_structProjBodies ms.declared.name p.nP (SND c) (FST c).type` >>
  Cases_on `CL_blockTables p rest` >> simp []
QED

(* Lean: ConLeche.blockTables_cons_none  Verify_Inductives_DirectInv.lean:150 *)
Theorem CL_blockTables_cons_none:
  !(p:CL_BlockShape) (ms:CL_MemberShape) (rest:CL_MemberShape list).
    CL_MemberShape_structCtorQ ms = NONE ==> CL_blockTables p (ms :: rest) = CL_blockTables p rest
Proof
  rw [Once CL_blockTables_def]
QED

(* Lean: ConLeche.blockTables_names  Verify_Inductives_DirectInv.lean:155 *)
Theorem CL_blockTables_names:
  !(p:CL_BlockShape) (l:CL_MemberShape list) (Q:CL_ProjTable list).
    CL_blockTables p l = SOME Q ==>
    (!(t:CL_ProjTable). MEM t Q ==> (?(ms:CL_MemberShape). MEM ms l /\ t.structName = ms.declared.name))
Proof
  gen_tac >> Induct_on `l` >- simp [CL_blockTables_def] >>
  rpt gen_tac >> disch_tac >> rpt strip_tac >>
  Cases_on `CL_MemberShape_structCtorQ h` >-
    (imp_res_tac CL_blockTables_cons_none >> metis_tac [MEM]) >>
  drule_then drule CL_blockTables_cons_some >>
  strip_tac >> gvs [] >>
  metis_tac []
QED

(* Lean: ConLeche.checkStructDomsAt_inv  Verify_Inductives_DirectInv.lean:186 *)
Theorem CL_checkStructDomsAt_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (j:num).
    CL_checkStructDomsAt_CheckM (CL_fueledOps mode FF) env off fvs doms j = CL_Except_ok () ==>
    (!(i:num).
       i < j ==>
       (?(a:CL_Expr) (b:CL_Expr).
          oEL i fvs = SOME a /\
          oEL i doms = SOME b /\
          CL_isDefEqCore mode F env FF (off + i) (CL_Expr_fvarTypeD a) b = CL_Except_ok T))
Proof
  rpt gen_tac >> Induct_on `j` >- simp [] >>
  Cases_on `oEL j fvs` >> Cases_on `oEL j doms` >>
  simp [Once CL_checkStructDomsAt_CheckM_def, CL_unwrapOr_CheckM_def,
        CL_Except_bind_simps, CL_Except_bind_ok, CL_fueledOps_def] >>
  disch_then (qx_choose_then `r` strip_assume_tac) >>
  Cases_on `r` >> fs [CL_Except_bind_simps, CL_fueledOps_def] >>
  rpt strip_tac >>
  Cases_on `i < j` >- metis_tac [] >>
  `i = j` by decide_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.residual_shape  Verify_Inductives_DirectInv.lean:229 *)
Theorem CL_residual_shape:
  !(e:CL_Expr) (f:CL_Expr) (ps:CL_Expr list) (nP:num) (nIdx:num).
    CL_Expr_getAppFn e = f ==>
    TAKE nP (CL_Expr_getAppArgs e) = ps ==>
    LENGTH (CL_Expr_getAppArgs e) = nP + nIdx ==>
    (?(es:CL_Expr list). e = CL_Expr_mkAppN f (ps ++ es) /\ LENGTH es = nIdx)
Proof
  rpt gen_tac >> rpt disch_tac >>
  qexists_tac `DROP nP (CL_Expr_getAppArgs e)` >>
  conj_tac >-
    (qpat_x_assum `TAKE _ _ = _` (SUBST1_TAC o SYM) >>
     qpat_x_assum `CL_Expr_getAppFn _ = _` (SUBST1_TAC o SYM) >>
     simp [CL_Expr_mkAppN_getApp]) >>
  simp [LENGTH_DROP]
QED

(* Lean: ConLeche.checkSumTele_shape  Verify_Inductives_DirectInv.lean:243 *)
Theorem CL_checkSumTele_shape:
  !(n:num) (cvTa0:CL_ConstantVal) (cvTa:CL_ConstantVal) (s:CL_Level).
    CL_checkSumTele_CheckM n cvTa0 = CL_Except_ok (cvTa, s) ==>
    cvTa = cvTa0 /\ (?(bs:CL_Expr list). CL_Expr_stripPis n cvTa0.type = SOME (bs, CL_Expr_sort s))
Proof
  rpt gen_tac >> simp [CL_checkSumTele_CheckM_def] >>
  Cases_on `CL_Expr_stripPis n cvTa0.type` >> simp [] >>
  PairCases_on `x` >> Cases_on `x1` >> simp []
QED
