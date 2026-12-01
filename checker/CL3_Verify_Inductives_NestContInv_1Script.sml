Theory CL3_Verify_Inductives_NestContInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Kernel_ExprOps CL_Verify_Shift_1
  CLT_Verify_Shift CL_Verify_Abstract_1 CLT3_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Name
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Core
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reducedFormer_run[local]:
  CL_reducedFormer_CheckM ops env cv n = CL_Except_ok cvR ==>
  ?bs s. CL_whnfTelescope_CheckM ops env 0 n cv.type = CL_Except_ok (bs,s) /\
    cvR = (<| name := cv.name; levelParams := cv.levelParams;
              type := CL_closeTelescope bs 0 (CL_Expr_sort s) |> : CL_ConstantVal)
Proof
  simp [CL_reducedFormer_CheckM_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `p` strip_assume_tac) >>
  PairCases_on `p` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.reducedFormer_cv  Verify_Inductives_NestContInv.lean:27 *)
Theorem CL_reducedFormer_cv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (cvR:CL_ConstantVal) (n:num).
    CL_reducedFormer_CheckM ops env cv n = CL_Except_ok cvR ==>
    cvR = (<| name := cv.name ; levelParams := cv.levelParams ; type := cvR.type |> : CL_ConstantVal)
Proof
  rpt strip_tac >> drule reducedFormer_run >> strip_tac >> simp []
QED

Theorem whnfTelescope_zero_run[local]:
  CL_whnfTelescope_CheckM ops env i 0 e = CL_Except_ok (bs,s) ==> bs = []
Proof
  simp [CL_whnfTelescope_CheckM_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >> Cases_on `a` >> gvs []
QED

Theorem whnfTelescope_suc_run[local]:
  CL_whnfTelescope_CheckM ops env i (SUC n) e = CL_Except_ok (bs,s) ==>
  ?dom body tail. ops.whnf env i e = CL_Except_ok (CL_Expr_forallE dom body) /\
    CL_whnfTelescope_CheckM ops env (i + 1) n
      (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0) = CL_Except_ok (tail,s) /\
    bs = dom :: tail
Proof
  simp [CL_whnfTelescope_CheckM_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >> Cases_on `a` >> gvs [] >>
  qpat_x_assum `CL_Except_bind _ _ = _` mp_tac >> simp [CL_Except_bind_ok] >>
  disch_then (qx_choose_then `p` strip_assume_tac) >>
  PairCases_on `p` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.whnfTelescope_wscoped  Verify_Inductives_NestContInv.lean:38 *)
Theorem CL_whnfTelescope_wscoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(n:num) (i:num) (e:CL_Expr) (bs:CL_Expr list) (s:CL_Level).
       CL_whnfTelescope_CheckM ops env i n e = CL_Except_ok (bs, s) ==>
       CL_Expr_WScoped i e ==>
       (!(k:num) (nd:CL_Expr). oEL k bs = SOME nd ==> CL_Expr_WScoped (i + k) nd))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `n`
  >- (rpt strip_tac >> drule_then SUBST_ALL_TAC whnfTelescope_zero_run >> fs [oEL_def]) >>
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP whnfTelescope_suc_run) >>
  strip_tac >>
  `CL_Expr_WScoped i (CL_Expr_forallE dom body)` by metis_tac [] >>
  fs [CL_Expr_WScoped_def] >>
  rpt gen_tac >> Cases_on `k` >> simp [oEL_def, ADD_CLAUSES] >> strip_tac >> gvs [] >>
  `CL_Expr_WScoped (i + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)`
    by metis_tac [CL_Expr_WScoped_instantiate1] >>
  REWRITE_TAC [numLib.DECIDE ``!i k. SUC (i + k) = i + 1 + k``] >>
  metis_tac []
QED

(* Lean: ConLeche.whnfTelescope_bounded  Verify_Inductives_NestContInv.lean:80 *)
Theorem CL_whnfTelescope_bounded:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    (!(n:num) (i:num) (e:CL_Expr) (bs:CL_Expr list) (s:CL_Level).
       CL_whnfTelescope_CheckM ops env i n e = CL_Except_ok (bs, s) ==>
       CL_Expr_looseBVarsBounded 0 e ==>
       (!(nd:CL_Expr). MEM nd bs ==> CL_Expr_looseBVarsBounded 0 nd))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `n`
  >- (rpt strip_tac >> drule_then SUBST_ALL_TAC whnfTelescope_zero_run >> fs []) >>
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP whnfTelescope_suc_run) >>
  strip_tac >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_forallE dom body)` by metis_tac [] >>
  fs [CL_Expr_looseBVarsBounded_def] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)`
    by (irule CL_looseBVarsBounded_instantiate1 >> simp []) >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.reducedFormer_hasFvar  Verify_Inductives_NestContInv.lean:118 *)
Theorem CL_reducedFormer_hasFvar:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (cvR:CL_ConstantVal) (n:num).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    CL_reducedFormer_CheckM ops env cv n = CL_Except_ok cvR ==>
    ~CL_Expr_hasFvar cv.type ==>
    ~CL_Expr_hasFvar cvR.type
Proof
  rpt gen_tac >> ntac 3 disch_tac >>
  drule_then strip_assume_tac reducedFormer_run >> gvs [] >>
  irule CL_Expr_not_hasFvar_of_fvarsBelow_zero >> irule CL_Expr_WScoped_fvarsBelow >>
  irule CL_closeTelescope_wscoped >> simp [CL_Expr_WScoped_def] >>
  `CL_Expr_WScoped 0 cv.type` by simp [CL_Expr_WScoped_of_not_hasFvar] >>
  qspecl_then [`ops`, `env`] mp_tac CL_whnfTelescope_wscoped >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`n`, `0`, `cv.type`, `bs`, `s`] mp_tac) >> simp []
QED

(* Lean: ConLeche.reducedFormer_looseBVars  Verify_Inductives_NestContInv.lean:135 *)
Theorem CL_reducedFormer_looseBVars:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (cvR:CL_ConstantVal) (n:num).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    CL_reducedFormer_CheckM ops env cv n = CL_Except_ok cvR ==>
    CL_Expr_looseBVarsBounded 0 cv.type ==>
    CL_Expr_looseBVarsBounded 0 cvR.type
Proof
  rpt gen_tac >> ntac 3 disch_tac >>
  drule_then strip_assume_tac reducedFormer_run >> gvs [] >>
  irule CL_closeTelescope_bounded >> simp [CL_Expr_looseBVarsBounded_def] >>
  qspecl_then [`ops`, `env`] mp_tac CL_whnfTelescope_bounded >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`n`, `0`, `cv.type`, `bs`, `s`] mp_tac) >> simp []
QED

(* Lean: ConLeche.familyTelescope_cases  Verify_Inductives_NestContInv.lean:152 *)
Theorem CL_familyTelescope_cases:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (ty:CL_Expr).
    CL_familyTelescope_CheckM ops env cv caps = CL_Except_ok ty ==>
    ~CL_formerDefHeaded cv /\ ty = cv.type \/
    CL_formerDefHeaded cv /\
    (?(cvR:CL_ConstantVal).
       CL_reducedFormer_CheckM ops env cv (caps.nparams + caps.nIdx) = CL_Except_ok cvR /\ ty = cvR.type)
Proof
  rpt gen_tac >> Cases_on `CL_formerDefHeaded cv` >>
  simp [CL_familyTelescope_CheckM_def, CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.familyTelescope_hasFvar  Verify_Inductives_NestContInv.lean:172 *)
Theorem CL_familyTelescope_hasFvar:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (ty:CL_Expr).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    CL_familyTelescope_CheckM ops env cv caps = CL_Except_ok ty ==>
    ~CL_Expr_hasFvar cv.type ==>
    ~CL_Expr_hasFvar ty
Proof
  rpt gen_tac >> ntac 3 disch_tac >>
  drule_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `cvR` strip_assume_tac)))
    CL_familyTelescope_cases >> gvs [] >>
  qspecl_then [`ops`, `env`, `cv`, `cvR`, `caps.nparams + caps.nIdx`] mp_tac
    CL_reducedFormer_hasFvar >>
  impl_tac >- first_assum ACCEPT_TAC >> simp []
QED

(* Lean: ConLeche.familyTelescope_bounded  Verify_Inductives_NestContInv.lean:182 *)
Theorem CL_familyTelescope_bounded:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (ty:CL_Expr).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    CL_familyTelescope_CheckM ops env cv caps = CL_Except_ok ty ==>
    CL_Expr_looseBVarsBounded 0 cv.type ==>
    CL_Expr_looseBVarsBounded 0 ty
Proof
  rpt gen_tac >> ntac 3 disch_tac >>
  drule_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `cvR` strip_assume_tac)))
    CL_familyTelescope_cases >> gvs [] >>
  qspecl_then [`ops`, `env`, `cv`, `cvR`, `caps.nparams + caps.nIdx`] mp_tac
    CL_reducedFormer_looseBVars >>
  impl_tac >- first_assum ACCEPT_TAC >> simp []
QED

(* Lean: ConLeche.NestInstFacts  Verify_Inductives_NestContInv.lean:193 *)
Definition CL_NestInstFacts_def:
  CL_NestInstFacts (ctx:CL_NestCtx) (hi:num) (key:CL_NestKey) (lps:CL_Name list) (tyC:CL_Expr) (nI:num)
    (cty:CL_Expr) <=>
    LENGTH key.lvls = LENGTH lps /\
    IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC) /\
    CL_instPisWith key.ds (CL_Expr_instantiateLevelParams lps key.lvls tyC) = SOME cty /\
    (?(s:CL_Level). SND (CL_Expr_piBinders cty) = CL_Expr_sort s /\ CL_Level_isEquiv s ctx.sort = SOME T) /\
    ~EXISTS (\(b:CL_Expr). CL_Expr_nestOcc ctx.names ctx.nP hi b) (FST (CL_Expr_piBinders cty)) /\
    nI = LENGTH (FST (CL_Expr_piBinders cty))
End

Theorem nestInst_guards_ok[local]:
  (((if P then m else CL_Except_error err) = CL_Except_ok v) <=>
    P /\ m = CL_Except_ok v) /\
  (((if P then CL_Except_error err else m) = CL_Except_ok v) <=>
    ~P /\ m = CL_Except_ok v)
Proof
  Cases_on `P` >> simp []
QED

Theorem nestInst_option_ok[local]:
  (CL_unwrapOr_CheckM x err = CL_Except_ok v <=> x = SOME v) /\
  (CL_liftFueled_CheckM what x = CL_Except_ok v <=> x = SOME v)
Proof
  Cases_on `x` >> simp [CL_unwrapOr_CheckM_def, CL_liftFueled_CheckM_def]
QED

(* Lean: ConLeche.nestInstType_inv  Verify_Inductives_NestContInv.lean:205 *)
Theorem CL_nestInstType_inv:
  !(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (env:CL_Env) (hi:num) (key:CL_NestKey) (nI:num) (cty:CL_Expr).
    CL_nestInstType_CheckM ctx ops env hi key = CL_Except_ok (nI, cty) ==>
    (?(cvC:CL_ConstantVal) (caps:CL_IndCaps) (tyC:CL_Expr).
       ctx.findQ key.cname = SOME (CL_ConstantInfo_indInfo cvC caps) /\
       CL_familyTelescope_CheckM ops env cvC caps = CL_Except_ok tyC /\
       CL_NestInstFacts ctx hi key cvC.levelParams tyC nI cty)
Proof
  rpt gen_tac >> simp [CL_nestInstType_CheckM_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `p` strip_assume_tac) >> PairCases_on `p` >>
  fs [CL_Except_bind_simps, CL_Except_bind_ok, nestInst_guards_ok, nestInst_option_ok] >>
  Cases_on `ctx.findQ key.cname` >> fs [] >> Cases_on `x` >> gvs [] >>
  rpt (qpat_x_assum `?u. _` strip_assume_tac >> gvs []) >>
  Cases_on `SND (CL_Expr_piBinders cty)` >> gvs [CL_NestInstFacts_def] >>
  metis_tac []
QED
