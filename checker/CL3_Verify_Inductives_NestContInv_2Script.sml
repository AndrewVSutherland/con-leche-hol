Theory CL3_Verify_Inductives_NestContInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Level CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CLT3_Kernel_Core CLT3_Kernel_CheckerBase
  CLT_Kernel_Basis_Names CLT3_Kernel_ExprOps CL_Kernel_Name_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_NestContInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.nestOcc_mono_hi  Verify_Inductives_NestContInv.lean:265 *)
Theorem CL_Expr_nestOcc_mono_hi:
  !(names:CL_Name list) (lo:num) (hi:num) (hi':num).
    hi' <= hi ==> (!(e:CL_Expr). CL_Expr_nestOcc names lo hi' e ==> CL_Expr_nestOcc names lo hi e)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [CL_Expr_nestOcc_def] >>
  metis_tac [LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.nestInstType_of  Verify_Inductives_NestContInv.lean:284 *)
Theorem CL_nestInstType_of:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (hi:num) (key:CL_NestKey) (cvC:CL_ConstantVal) (caps:CL_IndCaps) (tyC:CL_Expr) (cty:CL_Expr) (nI:num).
    ctx.findQ key.cname = SOME (CL_ConstantInfo_indInfo cvC caps) ==>
    CL_familyTelescope_CheckM ops env cvC caps = CL_Except_ok tyC ==>
    CL_NestInstFacts ctx hi key cvC.levelParams tyC nI cty ==>
    CL_nestInstType_CheckM ctx ops env hi key = CL_Except_ok (nI, cty)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_NestInstFacts_def] >> strip_tac >>
  gvs [CL_nestInstType_CheckM_def, CL_unwrapOr_CheckM_def,
       CL_liftFueled_CheckM_def, CL_Except_bind_simps, EXISTS_MEM] >>
  IF_CASES_TAC >> fs [EVERY_MEM] >> metis_tac []
QED

(* Lean: ConLeche.NestInstFacts.mono_hi  Verify_Inductives_NestContInv.lean:297 *)
Theorem CL_NestInstFacts_mono_hi:
  !(ctx:CL_NestCtx) (hi:num) (hi':num).
    hi' <= hi ==>
    (!(key:CL_NestKey) (lps:CL_Name list) (tyC:CL_Expr) (cty:CL_Expr) (nI:num).
       CL_NestInstFacts ctx hi key lps tyC nI cty ==> CL_NestInstFacts ctx hi' key lps tyC nI cty)
Proof
  rw [CL_NestInstFacts_def, EXISTS_MEM, EVERY_MEM] >>
  metis_tac [CL_Expr_nestOcc_mono_hi]
QED

Triviality guarded_ok:
  ((if b then m else CL_Except_error e) = CL_Except_ok a <=>
   b /\ m = CL_Except_ok a) /\
  ((if b then CL_Except_error e else m) = CL_Except_ok a <=>
   ~b /\ m = CL_Except_ok a)
Proof
  Cases_on `b` >> simp []
QED

(* Lean: ConLeche.nestInstType_mono_hi  Verify_Inductives_NestContInv.lean:308 *)
Theorem CL_nestInstType_mono_hi:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (hi:num) (hi':num).
    hi' <= hi ==>
    (!(key:CL_NestKey) (nI:num) (cty:CL_Expr).
       CL_nestInstType_CheckM ctx ops env hi key = CL_Except_ok (nI, cty) ==>
       CL_nestInstType_CheckM ctx ops env hi' key = CL_Except_ok (nI, cty))
Proof
  simp [CL_nestInstType_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok,
        guarded_ok, pairTheory.EXISTS_PROD, EXISTS_MEM, EVERY_MEM] >>
  rpt strip_tac >>
  qexistsl_tac [`p_1`, `p_2`] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qexists_tac `tyC` >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qexists_tac `ty` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  qexists_tac `s` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac [CL_Expr_nestOcc_mono_hi]
QED

Triviality unwrap_ok:
  CL_unwrapOr_CheckM opt err = CL_Except_ok x <=> opt = SOME x
Proof
  Cases_on `opt` >> simp [CL_unwrapOr_CheckM_def]
QED


(* Lean: ConLeche.nestCont_inv  Verify_Inductives_NestContInv.lean:320 *)
Theorem CL_nestCont_inv:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (st:CL_NestState) (k:CL_NestFieldKind) (st':CL_NestState).
    CL_nestCont_CheckM ctx ops env rec prog kb n us args st = CL_Except_ok (k, st') ==>
    (?(nPc:num) (L:(CL_ConstantVal # num) list).
       CL_nestContainer ctx n = SOME (nPc, L) /\
       nPc <= LENGTH args /\
       EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
         (DROP nPc args) /\
       n <> CL_quotName /\
       EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog))
         (TAKE nPc args) /\
       (?(nI:num) (cty:CL_Expr).
          CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
            (<| cname := n ; lvls := us ; ds := TAKE nPc args |> : CL_NestKey) =
            CL_Except_ok (nI, cty) /\
          LENGTH args = nPc + nI /\
          CL_nestContKey_CheckM ctx ops env rec prog kb n us (TAKE nPc args) nPc cty st =
            CL_Except_ok (k, st')))
Proof
  simp [CL_nestCont_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok,
        unwrap_ok, guarded_ok, pairTheory.EXISTS_PROD, DE_MORGAN_THM,
        NOT_LESS, EVERY_MEM] >>
  metis_tac [ADD_COMM]
QED
